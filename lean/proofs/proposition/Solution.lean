import Target
import ExactRadixSpeed

open RadixTower


private theorem RadixTower.modEq_family {r p : ℕ} (hr : 1 < r) (hp : p ∈ r.primeFactors)
    (hmax : ∀ q ∈ r.primeFactors, r.factorization q ≤ r.factorization p)
    (t b k : ℕ) :
    Nat.ModEq (r ^ k) (tower (family r t) b) (tower (family r t) (b+1)) ↔
      k ≤ b+1+(b+1)/r.factorization p := by
  rw [Nat.modEq_iff_dvd' (tower_increases (family_gt_one hr t) (Nat.lt_succ_self b)).le]
  exact exact_divisibility hr hp hmax t b k

theorem RadixTower.speed_formula {r p : ℕ} (hr : 1 < r) (hp : p ∈ r.primeFactors)
    (hmax : ∀ q ∈ r.primeFactors, r.factorization q ≤ r.factorization p)
    (t b v : ℕ) (hb : 1 ≤ b) (hs : TetrationSpeedAt r (family r t) b v) :
    b+b/r.factorization p+v = b+1+(b+1)/r.factorization p := by
  obtain ⟨_, n, h₁, h₂, h₃, h₄⟩ := hs
  have hb' : b-1+1=b := by omega
  have h₁' := (modEq_family hr hp hmax t (b-1) n)
  have h₂' := (modEq_family hr hp hmax t (b-1) (n+1))
  have h₃' := (modEq_family hr hp hmax t b (n+v))
  have h₄' := (modEq_family hr hp hmax t b (n+v+1))
  have first : n=b+b/r.factorization p := by
    change Nat.ModEq (r^n) (tower (family r t) (b-1)) (tower (family r t) b) at h₁
    change ¬Nat.ModEq (r^(n+1)) (tower (family r t) (b-1)) (tower (family r t) b) at h₂
    rw [hb'] at h₁' h₂'
    have le := h₁'.mp h₁
    have lt := mt h₂'.mpr h₂
    omega
  have last : n+v=b+1+(b+1)/r.factorization p := by
    have le := h₃'.mp h₃
    have lt := mt h₄'.mpr h₄
    omega
  omega

theorem RadixTower.not_constant {r p : ℕ} (hr : 1 < r) (hp : p ∈ r.primeFactors)
    (he : 2 ≤ r.factorization p)
    (hmax : ∀ q ∈ r.primeFactors, r.factorization q ≤ r.factorization p) (t : ℕ) :
    ¬ ∃ v : ℕ, TetrationConstantSpeed r (family r t) v := by
  rintro ⟨v,B,hB,hSpeed⟩
  let e := r.factorization p
  have e2 : 2 ≤ e := he
  let b := e*(B+1)
  have hb : B ≤ b := by
    have h := Nat.le_mul_of_pos_left (B+1) (by omega : 0 < e)
    omega
  have hbl : 1 ≤ b := hB.trans hb
  have hbdiv : b/e = B+1 := by simp [b,Nat.mul_div_cancel_left _ (by omega : 0 < e)]
  have hbdivNext : (b+1)/e = B+1 := by
    rw [show b+1 = 1+e*(B+1) by omega, Nat.add_mul_div_left _ _ (by omega)]
    have h : 1/e=0 := Nat.div_eq_of_lt (by omega)
    omega
  have first := speed_formula hr hp hmax t b v hbl (hSpeed b hb)
  change b+b/e+v=b+1+(b+1)/e at first
  rw [hbdiv,hbdivNext] at first
  have hv : v=1 := by omega
  let c := e*(B+2)-1
  have hc : B ≤ c := by
    have h := Nat.le_mul_of_pos_left (B+2) (by omega : 0 < e)
    dsimp [c]
    omega
  have hcnext : c+1=e*(B+2) := by
    have h := Nat.mul_pos (by omega : 0 < e) (show 0<B+2 by omega)
    dsimp [c]
    omega
  have hcdiv : c/e=B+1 := by
    have eq : c = (e-1)+e*(B+1) := by
      dsimp [c]
      rw [show B+2 = (B+1)+1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    rw [eq,Nat.add_mul_div_left _ _ (by omega)]
    simp [Nat.div_eq_of_lt (by omega : e-1<e)]
  have hcdivNext : (c+1)/e=B+2 := by rw [hcnext, Nat.mul_div_cancel_left _ (by omega)]
  have second := speed_formula hr hp hmax t c v (hB.trans hc) (hSpeed c hc)
  change c+c/e+v=c+1+(c+1)/e at second
  rw [hcdiv,hcdivNext,hv] at second
  omega


theorem wishpool_solution : wishpool_target_prop := by
  intro r hr hs
  obtain ⟨p,hp,he,hmax⟩ := RadixTower.exists_largest_exponent hr hs
  apply Set.infinite_of_injective_forall_mem (RadixTower.family_injective hr)
  intro t
  exact ⟨RadixTower.family_gt_one hr t,RadixTower.family_coprime r t,
    RadixTower.not_constant hr hp he hmax t⟩
