import Mathlib

open Finset

namespace RadixTower

def rad (r : ℕ) : ℕ := ∏ p ∈ r.primeFactors, p

theorem rad_pos (r : ℕ) : 0 < rad r :=
  Finset.prod_pos (fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem factorization_rad {r p : ℕ} (hp : p ∈ r.primeFactors) :
    (rad r).factorization p = 1 := by
  unfold rad
  rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  simp only [Finset.sum_apply']
  rw [Finset.sum_eq_single p]
  · exact (Nat.prime_of_mem_primeFactors hp).factorization_self
  · intro q hq hne
    simp [(Nat.prime_of_mem_primeFactors hq).factorization, hne]
  · exact fun h => (h hp).elim

def family (r t : ℕ) : ℕ := 1 + r * rad r * (1+r*t)

theorem family_gt_one {r : ℕ} (hr : 1 < r) (t : ℕ) : 1 < family r t := by
  unfold family
  have : 0 < r * rad r * (1+r*t) := by positivity [rad_pos r]
  omega

theorem family_injective {r : ℕ} (hr : 1 < r) : Function.Injective (family r) := by
  have pos : 0 < r * rad r := by positivity [rad_pos r]
  intro x y h
  unfold family at h
  have hxy : 1+r*x = 1+r*y := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel h)
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (Nat.add_left_cancel hxy)

theorem family_coprime (r t : ℕ) : r.Coprime (family r t) := by
  rw [Nat.coprime_comm]
  unfold family
  have h : r ∣ r * rad r * (1+r*t) := dvd_mul_of_dvd_left (dvd_mul_right r (rad r)) _
  obtain ⟨k,hk⟩ := h
  rw [hk]
  simp

theorem family_val {r p : ℕ} (hr : 1 < r) (hp : p ∈ r.primeFactors) (t : ℕ) :
    padicValNat p (family r t - 1) = r.factorization p + 1 := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have hpr : p ∣ r := (Nat.mem_primeFactors.mp hp).2.1
  have hnd : ¬ p ∣ 1 + r*t := by
    intro h
    have hd : p ∣ r*t := dvd_mul_of_dvd_left hpr _
    have := Nat.dvd_sub h hd
    rw [Nat.add_sub_cancel] at this
    exact prime.not_dvd_one this
  rw [← Nat.factorization_def _ prime]
  unfold family
  rw [Nat.add_sub_cancel_left, Nat.factorization_mul
    (mul_ne_zero (by omega) (rad_pos r).ne') (by positivity),
    Nat.factorization_mul (by omega) (rad_pos r).ne',
    Finsupp.add_apply, Finsupp.add_apply, factorization_rad hp,
    Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]

end RadixTower
