import Mathlib

/-!
AB75: questions about an unknown set, with at most `e` lies.
Lemma 2.1 with Corollary 2.2 (disjoint families), Lemma 2.4 (chain lemma) and the pair fact of Lemma 4.1 of the paper.
-/

namespace AB75

open Finset

variable {α : Type*} [DecidableEq α]

/-- An answer history: pairs (query, answer), `true` = YES. The latest pair is at the head;
`mism` does not depend on the order. -/
abbrev Hist (α : Type*) := List (Finset α × Bool)

/-- Number of YES-answered queries disjoint from `E` plus number of NO-answered queries
meeting `E`. -/
def mism (h : Hist α) (E : Finset α) : ℕ :=
  h.countP (fun p => decide (p.2 = true ∧ Disjoint p.1 E)) +
  h.countP (fun p => decide (p.2 = false ∧ ¬ Disjoint p.1 E))

/-- `E` is alive: at most `e` answers of the history are false for `E`. -/
def Alive (e : ℕ) (h : Hist α) (E : Finset α) : Prop := mism h E ≤ e

instance (e : ℕ) (h : Hist α) (E : Finset α) : Decidable (Alive e h E) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- An adaptive strategy. Leaf output `some x`: "x is in E"; `none`: "E is empty". -/
inductive Strat (α : Type*) where
  | leaf (out : Option α) : Strat α
  | ask (F : Finset α) (yes no : Strat α) : Strat α

namespace Strat

/-- Largest number of questions on a path. -/
def depth : Strat α → ℕ
  | leaf _ => 0
  | ask _ Y N => max Y.depth N.depth + 1

/-- Every path has exactly `j` questions. -/
def Full : ℕ → Strat α → Prop
  | 0, leaf _ => True
  | j + 1, ask _ Y N => Full j Y ∧ Full j N
  | _, _ => False

/-- The leaves below a node with history `h`: their histories and outputs. -/
def leaves : Strat α → Hist α → List (Hist α × Option α)
  | leaf o, h => [(h, o)]
  | ask F Y N, h => Y.leaves ((F, true) :: h) ++ N.leaves ((F, false) :: h)

/-- The same queries, with the output at each leaf replaced by a function of its history. -/
def relabel (f : Hist α → Option α) : Strat α → Hist α → Strat α
  | leaf _, h => leaf (f h)
  | ask F Y N, h => ask F (Y.relabel f ((F, true) :: h)) (N.relabel f ((F, false) :: h))

end Strat

open Strat

/-- The output `o` is right for the history `h`: `some x` needs `x ∈ E` for every alive `E`,
`none` needs every alive `E` to be empty. -/
def Right (e : ℕ) (h : Hist α) : Option α → Prop
  | some x => ∀ E : Finset α, Alive e h E → x ∈ E
  | none => ∀ E : Finset α, Alive e h E → E = ∅

/-- The subtree `T` at a node with history `h` is correct for at most `e` lies in all.
A correct strategy is `Correct e T []`. -/
def Correct (e : ℕ) (T : Strat α) (h : Hist α) : Prop :=
  ∀ l ∈ T.leaves h, Right e l.1 l.2

/-! ### The definition against the game itself -/

/-- Play `T` against the set `E`; `true` in the list means that the answer is a lie
(missing entries: the truth). Returns the output and the number of lies told. -/
def play (E : Finset α) : Strat α → List Bool → Option α × ℕ
  | leaf o, _ => (o, 0)
  | ask F Y N, L =>
      let lie := L.headD false
      let r := if (decide (¬ Disjoint F E) ^^ lie) = true then play E Y L.tail
               else play E N L.tail
      (r.1, r.2 + if lie = true then 1 else 0)

/-- What an output claims about `E`. -/
def Says (E : Finset α) : Option α → Prop
  | some x => x ∈ E
  | none => E = ∅

lemma mism_nil (E : Finset α) : mism ([] : Hist α) E = 0 := rfl

lemma mism_yes (F : Finset α) (h : Hist α) (E : Finset α) :
    mism ((F, true) :: h) E = mism h E + if Disjoint F E then 1 else 0 := by
  unfold mism
  by_cases hd : Disjoint F E <;> simp [hd] ; omega

lemma mism_no (F : Finset α) (h : Hist α) (E : Finset α) :
    mism ((F, false) :: h) E = mism h E + if Disjoint F E then 0 else 1 := by
  unfold mism
  by_cases hd : Disjoint F E <;> simp [hd] ; omega

lemma right_iff (e : ℕ) (h : Hist α) (o : Option α) :
    Right e h o ↔ ∀ E, Alive e h E → Says E o := by
  cases o <;> rfl

lemma correct_ask {e : ℕ} {F : Finset α} {Y N : Strat α} {h : Hist α} :
    Correct e (ask F Y N) h ↔ Correct e Y ((F, true) :: h) ∧ Correct e N ((F, false) :: h) := by
  unfold Correct
  simp only [leaves, List.mem_append]
  exact ⟨fun H => ⟨fun l hl => H l (Or.inl hl), fun l hl => H l (Or.inr hl)⟩,
    fun H l hl => hl.elim (H.1 l) (H.2 l)⟩

lemma correct_iff_play_aux (e : ℕ) (T : Strat α) : ∀ h : Hist α,
    Correct e T h ↔ ∀ (E : Finset α) (L : List Bool),
      mism h E + (play E T L).2 ≤ e → Says E (play E T L).1 := by
  induction T with
  | leaf o =>
    intro h
    simp [Correct, leaves, right_iff, play, Alive]
  | ask F Y N ihY ihN =>
    intro h
    rw [correct_ask, ihY, ihN]
    constructor
    · rintro ⟨HY, HN⟩ E L hL
      have h1 := HY E L.tail
      have h2 := HN E L.tail
      rw [mism_yes] at h1
      rw [mism_no] at h2
      by_cases hd : Disjoint F E <;> cases hl : L.headD false <;>
        simp only [play, hd, hl] at hL h1 h2 ⊢ <;> simp at hL h1 h2 ⊢ <;>
        first
          | exact h1 (by omega)
          | exact h2 (by omega)
    · intro H
      constructor
      · intro E L hL
        rw [mism_yes] at hL
        by_cases hd : Disjoint F E
        · have := H E (true :: L)
          simp [play, hd] at this hL
          exact this (by omega)
        · have := H E (false :: L)
          simp [play, hd] at this hL
          exact this (by omega)
      · intro E L hL
        rw [mism_no] at hL
        by_cases hd : Disjoint F E
        · have := H E (false :: L)
          simp [play, hd] at this hL
          exact this (by omega)
        · have := H E (true :: L)
          simp [play, hd] at this hL
          exact this (by omega)

/-- `Correct` is the correctness of the game: for every set `E` and every pattern of lies with at
most `e` lies told, the output of the play is true of `E`. -/
theorem correct_iff_play (e : ℕ) (T : Strat α) :
    Correct e T [] ↔ ∀ (E : Finset α) (L : List Bool),
      (play E T L).2 ≤ e → Says E (play E T L).1 := by
  simpa [mism_nil] using correct_iff_play_aux e T []

/-! ### Lemma 2.1: disjoint families -/

/-- `V e j` = sum of `C(j,i)` over `i ≤ e`. -/
def V (e j : ℕ) : ℕ := ∑ i ∈ range (e + 1), j.choose i

/-- `V_(e-u)(j)`, and 0 if `u > e`. -/
def weight (e u j : ℕ) : ℕ := if u ≤ e then V (e - u) j else 0

lemma V_succ_succ (e j : ℕ) : V (e + 1) (j + 1) = V (e + 1) j + V e j := by
  unfold V
  induction e with
  | zero => simp [sum_range_succ]; ring
  | succ e ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => j.choose i) (e + 1 + 1),
      sum_range_succ (fun i => j.choose i) (e + 1), Nat.choose_succ_succ]
    ring

/-- Conservation: the weights in the two children add up to the weight at the node. -/
lemma weight_succ (e u j : ℕ) : weight e u (j + 1) = weight e u j + weight e (u + 1) j := by
  unfold weight
  rcases lt_trichotomy u e with h | h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show u + d + 1 - u = d + 1 by omega, show u + d + 1 - (u + 1) = d by omega, V_succ_succ]
  · subst h; simp [V]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma weight_zero (e u : ℕ) : weight e u 0 = if u ≤ e then 1 else 0 := by
  unfold weight V
  split_ifs with h
  · rw [sum_range_succ']; simp
  · rfl

lemma weight_le (e u j : ℕ) : weight e u j ≤ 2 ^ j := by
  induction j generalizing u with
  | zero => rw [weight_zero]; split_ifs <;> simp
  | succ j ih => rw [weight_succ, pow_succ]; have := ih u; have := ih (u + 1); omega

/-- First form: two different disjoint sets (one of them may be empty) are never both alive at a
leaf with a right output. -/
theorem disjoint_not_both_alive {e : ℕ} {h : Hist α} {o : Option α} (hr : Right e h o)
    {A B : Finset α} (hne : A ≠ B) (hd : Disjoint A B) : ¬ (Alive e h A ∧ Alive e h B) := by
  rintro ⟨hA, hB⟩
  cases o with
  | some x => exact (Finset.disjoint_left.mp hd (hr A hA)) (hr B hB)
  | none => exact hne ((hr A hA).trans (hr B hB).symm)

/-- The same for all leaves of a correct strategy, or of a correct subtree. -/
theorem disjoint_not_both_alive_at_leaf {e : ℕ} {T : Strat α} {h : Hist α} (hT : Correct e T h)
    {l : Hist α × Option α} (hl : l ∈ T.leaves h) {A B : Finset α} (hne : A ≠ B)
    (hd : Disjoint A B) : ¬ (Alive e l.1 A ∧ Alive e l.1 B) :=
  disjoint_not_both_alive (hT l hl) hne hd

lemma weight_children (e : ℕ) (F : Finset α) (h : Hist α) (E : Finset α) (j : ℕ) :
    weight e (mism h E) (j + 1) =
      weight e (mism ((F, true) :: h) E) j + weight e (mism ((F, false) :: h) E) j := by
  rw [weight_succ, mism_yes, mism_no]
  by_cases hd : Disjoint F E <;> simp [hd, add_comm]

/-- Leaf count, every `e`: in a complete tree of depth `j`, `E` is alive at exactly
`V_(e-mism E)(j)` leaves. -/
theorem alive_leaf_count (e : ℕ) (E : Finset α) : ∀ (j : ℕ) (T : Strat α) (h : Hist α),
    T.Full j → (T.leaves h).countP (fun l => decide (Alive e l.1 E)) = weight e (mism h E) j := by
  intro j
  induction j with
  | zero =>
    intro T h hT
    cases T with
    | leaf o => by_cases hm : mism h E ≤ e <;> simp [leaves, weight_zero, Alive, hm]
    | ask F Y N => exact absurd hT (by simp [Full])
  | succ j ih =>
    intro T h hT
    cases T with
    | leaf o => exact absurd hT (by simp [Full])
    | ask F Y N =>
      rw [leaves, List.countP_append, ih Y _ hT.1, ih N _ hT.2, weight_children e F]

/-- One lie: a set with mismatch 0 is alive at exactly `j+1` leaves, one with mismatch 1 at
exactly one. -/
theorem alive_leaf_count_one {j : ℕ} {T : Strat α} {h : Hist α} (hT : T.Full j) (E : Finset α) :
    (mism h E = 0 → (T.leaves h).countP (fun l => decide (Alive 1 l.1 E)) = j + 1) ∧
    (mism h E = 1 → (T.leaves h).countP (fun l => decide (Alive 1 l.1 E)) = 1) := by
  rw [alive_leaf_count 1 E j T h hT]
  constructor <;> intro H <;> rw [H] <;> simp [weight, V, sum_range_succ, add_comm]

/-- Lemma 2.1, volume form, every `e`: at a node with at most `j` questions left in a correct strategy,
the weights of the members of a pairwise disjoint family add up to at most `2^j`. The empty set may
be a member; the family is a set, so it occurs at most once. -/
theorem disjoint_family_bound (e : ℕ) (D : Finset (Finset α))
    (hD : (D : Set (Finset α)).PairwiseDisjoint id) :
    ∀ (T : Strat α) (h : Hist α) (j : ℕ), Correct e T h → T.depth ≤ j →
      ∑ E ∈ D, weight e (mism h E) j ≤ 2 ^ j := by
  intro T
  induction T with
  | leaf o =>
    intro h j hT _
    have hr : Right e h o := hT (h, o) (by simp [leaves])
    by_cases hex : ∃ E ∈ D, Alive e h E
    · obtain ⟨E, hE, hal⟩ := hex
      rw [Finset.sum_eq_single_of_mem E hE]
      · exact weight_le _ _ _
      · intro B hB hne
        have := disjoint_not_both_alive hr hne (hD hB hE hne)
        have hB' : ¬ mism h B ≤ e := fun hh => this ⟨hh, hal⟩
        simp [weight, hB']
    · push Not at hex
      rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro B hB
        have hB' : ¬ mism h B ≤ e := hex B hB
        simp [weight, hB']
  | ask F Y N ihY ihN =>
    intro h j hT hj
    simp only [depth] at hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [correct_ask] at hT
    have h1 := ihY _ j hT.1 (by omega)
    have h2 := ihN _ j hT.2 (by omega)
    rw [Finset.sum_congr rfl (fun E _ => weight_children e F h E j), Finset.sum_add_distrib,
      pow_succ]
    omega

/-- One lie: `z` members of mismatch 0 and `w` of mismatch 1 give `z(j+1) + w ≤ 2^j`. -/
theorem disjoint_family_bound_one (D : Finset (Finset α))
    (hD : (D : Set (Finset α)).PairwiseDisjoint id) (T : Strat α) (h : Hist α) (j : ℕ)
    (hT : Correct 1 T h) (hj : T.depth ≤ j) :
    #{E ∈ D | mism h E = 0} * (j + 1) + #{E ∈ D | mism h E = 1} ≤ 2 ^ j := by
  refine le_trans (le_of_eq ?_) (disjoint_family_bound 1 D hD T h j hT hj)
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rcases Nat.lt_or_ge 1 (mism h E) with hm | hm
  · simp [weight, show ¬ mism h E ≤ 1 by omega, show mism h E ≠ 0 by omega,
      show mism h E ≠ 1 by omega]
  · interval_cases mism h E <;> simp [weight, V, sum_range_succ, add_comm]

/-- Volume bound at the root: a correct strategy for `n` elements with at most `q` questions has
`(n+1) V_e(q) ≤ 2^q`. -/
theorem volume_bound {n : ℕ} (e q : ℕ) (T : Strat (Fin n)) (hT : Correct e T [])
    (hq : T.depth ≤ q) : (n + 1) * V e q ≤ 2 ^ q := by
  have hnot : (∅ : Finset (Fin n)) ∉ univ.image (fun x : Fin n => ({x} : Finset (Fin n))) := by
    simp
  have key := disjoint_family_bound e
    (insert ∅ (univ.image (fun x : Fin n => ({x} : Finset (Fin n))))) ?_ T [] q hT hq
  · simp only [mism_nil, Finset.sum_const, smul_eq_mul] at key
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ Finset.singleton_injective] at key
    simpa [weight] using key
  · intro A hA B hB hne
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, coe_univ, Set.mem_univ,
      true_and] at hA hB
    rcases hA with rfl | ⟨a, rfl⟩ <;> rcases hB with rfl | ⟨b, rfl⟩ <;>
      simp only [Function.onFun, id]
    · exact absurd rfl hne
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_right _
    · rw [Finset.disjoint_singleton]
      rintro rfl
      exact hne rfl

/-! ### Lemma 2.1, game form, and Corollary 2.2: the reduction to the Ulam game -/

section Ulam

variable {β : Type*} [DecidableEq β] [Fintype β]

/-- The Ulam strategy on the index set of a family `D`: the object `b` is in the query iff the
member `D b` meets the original query. -/
def toUlam (D : β → Finset α) : Strat α → Strat β
  | leaf _ => leaf none
  | ask F Y N => ask (univ.filter fun b => ¬ Disjoint F (D b)) (toUlam D Y) (toUlam D N)

/-- The `e`-lie Ulam game on the objects `β`, with starting mismatches `m0`, is won by the queries
of `T`: at every leaf at most one object has at most `e` mismatches in all. The mismatches of the
object `b` in a history are those of the set `{b}`. -/
def UlamWon (e : ℕ) (m0 : β → ℕ) (T : Strat β) (h : Hist β) : Prop :=
  ∀ l ∈ T.leaves h, ∀ b c : β, m0 b + mism l.1 {b} ≤ e → m0 c + mism l.1 {c} ≤ e → b = c

omit [DecidableEq β] in
lemma toUlam_depth (D : β → Finset α) (T : Strat α) : (toUlam D T).depth = T.depth := by
  induction T with
  | leaf o => rfl
  | ask F Y N ihY ihN => simp [toUlam, depth, ihY, ihN]

lemma toUlam_won_aux (e : ℕ) (D : β → Finset α) (hinj : Function.Injective D)
    (hD : ∀ b c, b ≠ c → Disjoint (D b) (D c)) (m0 : β → ℕ) (T : Strat α) :
    ∀ (h : Hist α) (h' : Hist β), Correct e T h →
      (∀ b, m0 b + mism h' {b} = mism h (D b)) → UlamWon e m0 (toUlam D T) h' := by
  induction T with
  | leaf o =>
    intro h h' hT hm l hl b c hb hc
    simp only [toUlam, leaves, List.mem_singleton] at hl
    subst hl
    by_contra hbc
    refine disjoint_not_both_alive (hT (h, o) (by simp [leaves])) (hinj.ne hbc) (hD b c hbc)
      ⟨?_, ?_⟩
    · show mism h (D b) ≤ e
      rw [← hm]; exact hb
    · show mism h (D c) ≤ e
      rw [← hm]; exact hc
  | ask F Y N ihY ihN =>
    intro h h' hT hm l hl
    rw [correct_ask] at hT
    simp only [toUlam, leaves, List.mem_append] at hl
    rcases hl with hl | hl
    · refine ihY _ _ hT.1 (fun b => ?_) l hl
      rw [mism_yes, mism_yes, ← hm b]
      by_cases hd : Disjoint F (D b) <;> simp [hd, add_assoc]
    · refine ihN _ _ hT.2 (fun b => ?_) l hl
      rw [mism_no, mism_no, ← hm b]
      by_cases hd : Disjoint F (D b) <;> simp [hd, add_assoc]

/-- Lemma 2.1, game form, every `e`: from a correct subtree at a node with history `h`, the Ulam game
with one object per member of a disjoint family, started with the same mismatches, is won with no
more questions. -/
theorem ulam_reduction (e : ℕ) (D : β → Finset α) (hinj : Function.Injective D)
    (hD : ∀ b c, b ≠ c → Disjoint (D b) (D c)) (T : Strat α) (h : Hist α) (hT : Correct e T h) :
    ∃ T' : Strat β, T'.depth = T.depth ∧ UlamWon e (fun b => mism h (D b)) T' [] :=
  ⟨toUlam D T, toUlam_depth D T,
    toUlam_won_aux e D hinj hD _ T h [] hT (fun b => by simp [mism_nil])⟩

/-- At the root: a correct strategy for `n` elements gives a winning strategy of the Ulam game on
`n+1` objects (`none` stands for the empty set) with the same number of questions. -/
theorem ulam_root {n : ℕ} (e : ℕ) (T : Strat (Fin n)) (hT : Correct e T []) :
    ∃ T' : Strat (Option (Fin n)), T'.depth = T.depth ∧ UlamWon e (fun _ => 0) T' [] := by
  have := ulam_reduction (β := Option (Fin n)) e
    (fun b => match b with | none => ∅ | some x => {x}) ?_ ?_ T [] hT
  · simpa [mism_nil] using this
  · intro b c hbc
    cases b <;> cases c <;> simp_all
  · intro b c hbc
    cases b <;> cases c <;> simp_all

end Ulam

/-! ### Lemma 2.4: the chain lemma -/

/-- The YES-answered queries of the history are totally ordered by inclusion. -/
def ChainHist (h : Hist α) : Prop :=
  ∀ F G : Finset α, (F, true) ∈ h → (G, true) ∈ h → F ⊆ G ∨ G ⊆ F

/-- A chain strategy: the YES-answered queries on every path form a chain. -/
def ChainStrat (T : Strat α) (h : Hist α) : Prop := ∀ l ∈ T.leaves h, ChainHist l.1

lemma mism_le_of_forall (h : Hist α) (A B : Finset α)
    (H1 : ∀ F, (F, true) ∈ h → Disjoint F A → Disjoint F B)
    (H2 : ∀ F, (F, false) ∈ h → Disjoint F B → Disjoint F A) : mism h A ≤ mism h B := by
  unfold mism
  refine add_le_add (List.countP_mono_left ?_) (List.countP_mono_left ?_)
  · rintro ⟨F, b⟩ hF hp
    simp only [decide_eq_true_eq] at hp ⊢
    obtain ⟨rfl, hd⟩ := hp
    exact ⟨rfl, H1 F hF hd⟩
  · rintro ⟨F, b⟩ hF hp
    simp only [decide_eq_true_eq] at hp ⊢
    obtain ⟨rfl, hd⟩ := hp
    exact ⟨rfl, fun hB => hd (H2 F hF hB)⟩

/-- Lemma 2.4, every `e`: if the YES-answered queries of a history form a chain, every nonempty `E`
contains `y` with `mism {y} ≤ mism E`. -/
theorem chain_lemma (h : Hist α) (hc : ChainHist h) (E : Finset α) (hE : E.Nonempty) :
    ∃ y ∈ E, mism h {y} ≤ mism h E := by
  classical
  have key : ∃ y ∈ E, ∀ F, (F, true) ∈ h → ¬ Disjoint F E → y ∈ F := by
    let S : Finset (Finset α) :=
      (h.map Prod.fst).toFinset.filter (fun F => (F, true) ∈ h ∧ ¬ Disjoint F E)
    by_cases hS : S.Nonempty
    · obtain ⟨G, hG, hmin⟩ := S.exists_min_image Finset.card hS
      have hG' := (Finset.mem_filter.mp hG).2
      obtain ⟨y, hyG, hyE⟩ := Finset.not_disjoint_iff.mp hG'.2
      refine ⟨y, hyE, fun F hF hd => ?_⟩
      have hFS : F ∈ S := Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(F, true), hF, rfl⟩), hF, hd⟩
      rcases hc G F hG'.1 hF with hs | hs
      · exact hs hyG
      · rw [Finset.eq_of_subset_of_card_le hs (hmin F hFS)]; exact hyG
    · obtain ⟨y, hy⟩ := hE
      refine ⟨y, hy, fun F hF hd => absurd ⟨F, ?_⟩ hS⟩
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨(F, true), hF, rfl⟩), hF, hd⟩
  obtain ⟨y, hyE, hy⟩ := key
  refine ⟨y, hyE, mism_le_of_forall h _ _ ?_ ?_⟩
  · intro F hF hd
    by_contra hn
    exact Finset.disjoint_singleton_right.mp hd (hy F hF hn)
  · intro F _ hd
    exact Finset.disjoint_of_subset_right (Finset.singleton_subset_iff.mpr hyE) hd

/-- At most one of the objects "empty set, singletons" is alive. -/
def OneObject (e : ℕ) (h : Hist α) : Prop :=
  ∀ A B : Finset α, #A ≤ 1 → #B ≤ 1 → Alive e h A → Alive e h B → A = B

/-- Lemma 2.4, leaves: for a chain history, some output is right iff at most one of the objects
"empty set, singletons" is alive. -/
theorem chain_leaf_iff (e : ℕ) (h : Hist α) (hc : ChainHist h) :
    (∃ o, Right e h o) ↔ OneObject e h := by
  constructor
  · rintro ⟨o, ho⟩ A B hA hB hAa hBa
    by_contra hne
    refine disjoint_not_both_alive ho hne ?_ ⟨hAa, hBa⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with ha | ha
    · rw [Finset.card_eq_zero.mp ha]; exact Finset.disjoint_empty_left _
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB with hb | hb
    · rw [Finset.card_eq_zero.mp hb]; exact Finset.disjoint_empty_right _
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp ha
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hb
    rw [Finset.disjoint_singleton]
    rintro rfl
    exact hne rfl
  · intro H
    by_cases hx : ∃ x : α, Alive e h {x}
    · obtain ⟨x, hx⟩ := hx
      refine ⟨some x, fun E hE => ?_⟩
      rcases E.eq_empty_or_nonempty with rfl | hne
      · exact absurd (H ∅ {x} (by simp) (by simp) hE hx).symm (Finset.singleton_ne_empty x)
      · obtain ⟨y, hyE, hy⟩ := chain_lemma h hc E hne
        have := H {y} {x} (by simp) (by simp) (le_trans hy hE) hx
        rwa [← Finset.singleton_injective this]
    · refine ⟨none, fun E hE => ?_⟩
      by_contra hne
      obtain ⟨y, _, hy⟩ := chain_lemma h hc E (Finset.nonempty_iff_ne_empty.mpr hne)
      exact hx ⟨y, le_trans hy hE⟩

omit [DecidableEq α] in
lemma leaves_relabel (f : Hist α → Option α) (T : Strat α) : ∀ h : Hist α,
    (T.relabel f h).leaves h = (T.leaves h).map (fun l => (l.1, f l.1)) := by
  induction T with
  | leaf o => intro h; rfl
  | ask F Y N ihY ihN => intro h; simp [relabel, leaves, ihY, ihN]

/-- Lemma 2.4, strategies: the leaves of a chain strategy can be labelled correctly, with the queries
kept, iff at every leaf at most one of the objects "empty set, singletons" is alive. -/
theorem chain_strategy_iff (e : ℕ) (T : Strat α) (h : Hist α) (hc : ChainStrat T h) :
    (∃ f, Correct e (T.relabel f h) h) ↔ ∀ l ∈ T.leaves h, OneObject e l.1 := by
  constructor
  · rintro ⟨f, hf⟩ l hl
    refine (chain_leaf_iff e l.1 (hc l hl)).mp ⟨f l.1, hf (l.1, f l.1) ?_⟩
    rw [leaves_relabel]
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  · intro H
    classical
    refine ⟨fun k => if hk : ∃ o, Right e k o then hk.choose else none, fun l hl => ?_⟩
    rw [leaves_relabel] at hl
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
    have hk : ∃ o, Right e l0.1 o := (chain_leaf_iff e l0.1 (hc l0 hl0)).mpr (H l0 hl0)
    simp only [dite_eq_left hk]
    exact hk.choose_spec

omit [DecidableEq α] in
/-- The histories at the leaves extend the history of the node, so a node of a chain strategy has a
chain history and `chain_lemma` applies at every node. -/
theorem chain_at_node (T : Strat α) : ∀ h : Hist α, ChainStrat T h → ChainHist h := by
  induction T with
  | leaf o => intro h hc; exact hc (h, o) (by simp [leaves])
  | ask F Y N ihY _ =>
    intro h hc A B hA hB
    exact ihY ((F, true) :: h) (fun l hl => hc l (by simp [leaves, hl])) A B
      (List.mem_cons_of_mem _ hA) (List.mem_cons_of_mem _ hB)

/-! ### The pair fact -/

/-- Two YES answers, `u` only in the first query, `v` only in the second: the pair has no
mismatch, each of its elements has one. So `chain_lemma` fails without its hypothesis. -/
theorem pair_fact (F₁ F₂ : Finset α) (u v : α) (hu₁ : u ∈ F₁) (hu₂ : u ∉ F₂) (hv₂ : v ∈ F₂)
    (hv₁ : v ∉ F₁) :
    mism [(F₁, true), (F₂, true)] {u, v} = 0 ∧ mism [(F₁, true), (F₂, true)] {u} = 1 ∧
      mism [(F₁, true), (F₂, true)] {v} = 1 := by
  simp [mism_yes, mism_nil, hu₁, hu₂, hv₁, hv₂]

/-! ### A control: the hypotheses can be met, with equality in the volume bound -/

/-- One element, one lie, three times the same question, majority. -/
def majority : Strat (Fin 1) :=
  let Q : Finset (Fin 1) := {0}
  ask Q (ask Q (leaf (some 0)) (ask Q (leaf (some 0)) (leaf none)))
    (ask Q (ask Q (leaf (some 0)) (leaf none)) (leaf none))

instance (e : ℕ) (h : Hist (Fin 1)) (o : Option (Fin 1)) : Decidable (Right e h o) := by
  cases o <;> unfold Right <;> infer_instance

theorem majority_correct : Correct 1 majority [] ∧ majority.depth = 3 ∧
    (1 + 1) * V 1 3 = 2 ^ 3 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  unfold Correct
  decide +kernel

/-- The same strategy is not correct for two lies. -/
theorem majority_not_two : ¬ Correct 2 majority [] := by
  unfold Correct
  decide +kernel

end AB75

#print axioms AB75.correct_iff_play
#print axioms AB75.disjoint_not_both_alive_at_leaf
#print axioms AB75.alive_leaf_count
#print axioms AB75.alive_leaf_count_one
#print axioms AB75.disjoint_family_bound
#print axioms AB75.disjoint_family_bound_one
#print axioms AB75.volume_bound
#print axioms AB75.ulam_reduction
#print axioms AB75.ulam_root
#print axioms AB75.chain_lemma
#print axioms AB75.chain_leaf_iff
#print axioms AB75.chain_strategy_iff
#print axioms AB75.chain_at_node
#print axioms AB75.pair_fact
#print axioms AB75.majority_correct
#print axioms AB75.majority_not_two
