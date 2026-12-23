import Mathlib

/-!
The arithmetic of Proposition 4.3, Example 4.2 and Theorem F of the paper.
-/

namespace AB75

open Finset

/-- `V e j` = sum of `C(j,i)` over `i ≤ e` (the definition of `Strategies.lean`). -/
def V (e j : ℕ) : ℕ := ∑ i ∈ range (e + 1), j.choose i

/-- `V_2(q) = 1 + q + q(q-1)/2`, written without a division; the subtraction is harmless at
`q = 0`, where the product is 0. -/
theorem V2_formula (q : ℕ) : 2 * V 2 q = 2 + 2 * q + q * (q - 1) := by
  have h := Nat.triangle_succ (q - 1)
  have h2 : q.choose 2 * 2 = q * (q - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self q).two_dvd
  simp only [V, sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right]
  omega

theorem V2_identity (q : ℕ) : 8 * V 2 q = (2 * q + 1) ^ 2 + 7 := by
  have h := V2_formula q
  cases q with
  | zero => simp at h ⊢; omega
  | succ p =>
    simp only [Nat.add_sub_cancel] at h
    nlinarith [h]

theorem V2_ninety : V 2 90 = 4096 ∧ V 2 90 = 2 ^ 12 := by decide +kernel

theorem V3_twentythree : V 3 23 = 2048 ∧ V 3 23 = 2 ^ 11 := by decide +kernel

/-- The Ramanujan-Nagell theorem (Nagell 1948), as a proposition: the integer solutions of
`x^2 + 7 = 2^k` are `x = ±1, ±3, ±5, ±11, ±181` with `k = 3, 4, 5, 7, 15`. Not proved here. -/
def RamanujanNagell : Prop :=
  ∀ (x : ℤ) (k : ℕ), x ^ 2 + 7 = 2 ^ k ↔
    (|x| = 1 ∧ k = 3) ∨ (|x| = 3 ∧ k = 4) ∨ (|x| = 5 ∧ k = 5) ∨ (|x| = 11 ∧ k = 7) ∨
      (|x| = 181 ∧ k = 15)

/-- The listed pairs are solutions, so only the other direction of `RamanujanNagell` is a
hypothesis. -/
theorem ramanujanNagell_solutions (x : ℤ) (k : ℕ)
    (h : (|x| = 1 ∧ k = 3) ∨ (|x| = 3 ∧ k = 4) ∨ (|x| = 5 ∧ k = 5) ∨ (|x| = 11 ∧ k = 7) ∨
      (|x| = 181 ∧ k = 15)) : x ^ 2 + 7 = 2 ^ k := by
  rw [← sq_abs]
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] <;> norm_num

/-- Proposition 4.3(a): `V_2(q) = 2^r` exactly for `(q,r)` = (0,0), (1,1), (2,2), (5,4), (90,12). -/
theorem V2_power_of_two (ramanujan_nagell : RamanujanNagell) (q r : ℕ) :
    V 2 q = 2 ^ r ↔
      (q = 0 ∧ r = 0) ∨ (q = 1 ∧ r = 1) ∨ (q = 2 ∧ r = 2) ∨ (q = 5 ∧ r = 4) ∨
        (q = 90 ∧ r = 12) := by
  constructor
  · intro h
    have h1 := V2_identity q
    rw [h] at h1
    have h2 : ((2 * q + 1 : ℕ) : ℤ) ^ 2 + 7 = 2 ^ (r + 3) := by
      rw [pow_add]
      exact_mod_cast (by omega : (2 * q + 1) ^ 2 + 7 = 2 ^ r * 2 ^ 3)
    have h3 := (ramanujan_nagell _ _).mp h2
    rw [abs_of_nonneg (Int.natCast_nonneg _)] at h3
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel

/-- Proposition 4.3(a) in words: `V_2(q)` is a power of two only for `q` in {0, 1, 2, 5, 90}. -/
theorem V2_power_of_two_set (ramanujan_nagell : RamanujanNagell) (q : ℕ) :
    (∃ r, V 2 q = 2 ^ r) ↔ q ∈ ({0, 1, 2, 5, 90} : Finset ℕ) := by
  simp only [V2_power_of_two ramanujan_nagell, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨r, h⟩; omega
  · rintro (h | h | h | h | h)
    exacts [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨12, by omega⟩]

/-- Theorem F, arithmetic step (`e = 3`, `q = 23`, `m = 4096`), for every integer `s1`; the bounds
`0 ≤ s1 ≤ 2048` are not needed. -/
theorem golay_no_split (s1 : ℤ) : (4 * s1 - 4096) * 19 ≠ 4096 * 3 := by omega

/-- The same step for `e = 2`, `q = 90`, `m = 2^78`. -/
theorem ninety_no_split (s1 : ℤ) : (4 * s1 - 2 ^ 78) * 87 ≠ 2 ^ 78 * 2 := by
  norm_num
  omega

/-- The same step for one lie, `q = 2^k - 1`, `m = 2^(q-k)`, `k ≥ 3`. -/
theorem hamming_no_split (k q : ℕ) (hk : 3 ≤ k) (hq : q = 2 ^ k - 1) (s1 : ℤ) :
    (4 * s1 - 2 ^ (q - k)) * ((q : ℤ) - 2) ≠ 2 ^ (q - k) := by
  intro h
  have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hev : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hodd : IsCoprime ((q : ℤ) - 2) 2 := by
    exact ⟨1, -(((q : ℤ) - 3) / 2), by omega⟩
  have hdvd : ((q : ℤ) - 2) ∣ 2 ^ (q - k) := ⟨4 * s1 - 2 ^ (q - k), by rw [mul_comm]; exact h.symm⟩
  have hu : IsUnit ((q : ℤ) - 2) := (hodd.pow_right).isUnit_of_dvd' dvd_rfl hdvd
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega

/-- Control: with 1 or 3 in place of 19 the equation of `golay_no_split` has a solution. -/
theorem golay_control : (4 * (4096 : ℤ) - 4096) * 1 = 4096 * 3 ∧
    (4 * (2048 : ℤ) - 4096) * 3 = 4096 * 3 := by norm_num

end AB75

#print axioms AB75.V2_formula
#print axioms AB75.V2_identity
#print axioms AB75.V2_ninety
#print axioms AB75.V3_twentythree
#print axioms AB75.ramanujanNagell_solutions
#print axioms AB75.V2_power_of_two
#print axioms AB75.V2_power_of_two_set
#print axioms AB75.golay_no_split
#print axioms AB75.ninety_no_split
#print axioms AB75.hamming_no_split
#print axioms AB75.golay_control
