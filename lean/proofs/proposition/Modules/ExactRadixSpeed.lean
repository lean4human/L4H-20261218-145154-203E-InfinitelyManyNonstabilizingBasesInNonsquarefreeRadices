import TowerValuation
import RadixArithmetic

open Finset

namespace RadixTower

theorem exists_largest_exponent {r : ℕ} (hr : 1 < r) (hs : ¬ Squarefree r) :
    ∃ p ∈ r.primeFactors, 2 ≤ r.factorization p ∧
      ∀ q ∈ r.primeFactors, r.factorization q ≤ r.factorization p := by
  classical
  obtain ⟨q,hq⟩ : ∃ q, 1 < r.factorization q := by
    by_contra! h
    exact hs (Nat.squarefree_of_factorization_le_one (by omega) h)
  have hmem : q ∈ r.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  obtain ⟨p,hp,heq⟩ := Finset.exists_mem_eq_sup r.primeFactors ⟨q,hmem⟩ r.factorization
  refine ⟨p,hp,?_,?_⟩
  · have h := Finset.le_sup (f := r.factorization) hmem
    rw [heq] at h
    omega
  · intro j hj
    exact heq ▸ Finset.le_sup (f := r.factorization) hj

theorem family_diff_val {r p : ℕ} (hr : 1 < r) (hp : p ∈ r.primeFactors) (t b : ℕ) :
    (diff (family r t) b).factorization p = (b+1) * (r.factorization p+1) := by
  have prime := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨prime⟩
  have hn := (family_gt_one hr t)
  have hv := family_val hr hp t
  have pos : 1 ≤ r.factorization p := by
    exact Nat.Prime.factorization_pos_of_dvd prime (by omega) (Nat.mem_primeFactors.mp hp).2.1
  have hd : p ∣ family r t - 1 := by
    have h : p ^ 1 ∣ family r t - 1 :=
      (padicValNat_dvd_iff_le (by omega : family r t-1 ≠ 0)).mpr (by rw [hv]; omega)
    simpa using h
  have hf : p=2 → 4 ∣ family r t - 1 := by
    intro he
    subst p
    change 2^2 ∣ _
    exact (padicValNat_dvd_iff_le (by omega : family r t-1 ≠ 0)).mpr (by rw [hv]; omega)
  rw [Nat.factorization_def _ prime, valuation_diff prime hn hd hf, hv]

theorem exact_divisibility {r p : ℕ} (hr : 1 < r) (hp : p ∈ r.primeFactors)
    (hmax : ∀ q ∈ r.primeFactors, r.factorization q ≤ r.factorization p)
    (t b k : ℕ) :
    r^k ∣ diff (family r t) b ↔ k ≤ (b+1) + (b+1)/r.factorization p := by
  let e := r.factorization p
  have he : 0 < e := Nat.pos_of_ne_zero (by
    change r.factorization p ≠ 0
    simpa [← Nat.support_factorization] using hp)
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ (by omega : r ≠ 0))
    (diff_pos (family_gt_one hr t) b).ne', Finsupp.le_def, Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  constructor
  · intro h
    have hq := h p
    rw [family_diff_val hr hp] at hq
    change k*e ≤ (b+1)*(e+1) at hq
    change k ≤ b+1+(b+1)/e
    by_contra! hh
    have hle : (b+1+((b+1)/e+1))*e ≤ k*e :=
      Nat.mul_le_mul_right _ (by omega)
    have hlt := Nat.lt_mul_div_succ (b+1) he
    rw [Nat.add_mul, Nat.mul_comm ((b+1)/e+1) e] at hle
    rw [Nat.mul_add, Nat.mul_one] at hq
    omega
  · intro hk q
    by_cases hq : q ∈ r.primeFactors
    · rw [family_diff_val hr hq]
      have hl := hmax q hq
      have hc : (b+1)/e * r.factorization q ≤ b+1 :=
        (Nat.mul_le_mul_left _ hl).trans (Nat.div_mul_le_self _ _)
      calc
        k * r.factorization q ≤ ((b+1)+(b+1)/e) * r.factorization q :=
          Nat.mul_le_mul_right _ hk
        _ ≤ (b+1)*(r.factorization q+1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
          omega
    · have : r.factorization q = 0 := by
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
        exact hq
      simp [this]

end RadixTower
