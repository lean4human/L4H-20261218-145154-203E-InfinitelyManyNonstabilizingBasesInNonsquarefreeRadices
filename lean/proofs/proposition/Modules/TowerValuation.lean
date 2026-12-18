import Mathlib

namespace RadixTower

def tower (a b : ℕ) := hyperoperation 4 a b

theorem tower_zero (a : ℕ) : tower a 0 = 1 := by simp [tower, hyperoperation_ge_three_eq_one]

theorem tower_succ (a b : ℕ) : tower a (b+1) = a ^ tower a b := by
  unfold tower
  rw [hyperoperation_recursion, hyperoperation_three]

theorem tower_increases {a : ℕ} (ha : 1 < a) : StrictMono (tower a) := by
  apply strictMono_nat_of_lt_succ
  intro b
  induction b with
  | zero => simpa [tower_zero, tower_succ] using ha
  | succ b ih =>
    change tower a (b+1) < tower a (b+1+1)
    calc
      tower a (b+1) = a ^ tower a b := tower_succ a b
      _ < a ^ tower a (b+1) := pow_lt_pow_right₀ ha ih
      _ = _ := (tower_succ a (b+1)).symm

def diff (a b : ℕ) := tower a (b+1) - tower a b

theorem diff_pos {a : ℕ} (ha : 1 < a) (b : ℕ) : 0 < diff a b :=
  Nat.sub_pos_of_lt (tower_increases ha (Nat.lt_succ_self _))

theorem diff_zero (a : ℕ) : diff a 0 = a - 1 := by
  simp [diff, tower_succ, tower_zero]

private theorem diff_step {a : ℕ} (ha : 1 < a) (b : ℕ) :
    diff a (b+1) = a ^ tower a b * (a ^ diff a b - 1) := by
  have h : tower a b ≤ tower a (b+1) := (tower_increases ha (Nat.lt_succ_self b)).le
  have he : tower a (b+1) = tower a b + diff a b := by
    unfold diff
    omega
  calc
    diff a (b+1) = a ^ tower a (b+1) - a ^ tower a b := by
      unfold diff
      rw [tower_succ a (b+1)]
      conv_lhs => arg 2; rw [tower_succ a b]
    _ = _ := by rw [he, pow_add, Nat.mul_sub, mul_one]

theorem valuation_diff {p a : ℕ} (hp : p.Prime) (ha : 1 < a) (hd : p ∣ a-1)
    (hfour : p = 2 → 4 ∣ a-1) (b : ℕ) :
    padicValNat p (diff a b) = (b+1) * padicValNat p (a-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hna : ¬ p ∣ a := by
    intro h
    have h1 : p ∣ 1 := by
      convert Nat.dvd_sub h hd using 1
      omega
    exact hp.not_dvd_one h1
  have hval : 1 ≤ padicValNat p (a-1) :=
    (padicValNat_dvd_iff_le (by omega : a-1 ≠ 0)).mp (by simpa using hd)
  induction b with
  | zero => simp [diff_zero]
  | succ b ih =>
    have hn := (diff_pos ha b).ne'
    have hl : 1 < a ^ diff a b := one_lt_pow₀ ha hn
    have hpow : padicValNat p (a ^ diff a b - 1) =
        padicValNat p (a-1) + padicValNat p (diff a b) := by
      by_cases ht : p = 2
      · subst p
        have heven : Even (diff a b) := by
          apply even_iff_two_dvd.mpr
          change 2 ^ 1 ∣ diff a b
          apply (padicValNat_dvd_iff_le hn).mpr
          rw [ih]
          exact Nat.mul_pos (by omega) (by omega)
        have hplus : padicValNat 2 (a+1) = 1 := by
          have h2 : 2 ∣ a+1 := by omega
          have hn4 : ¬ 4 ∣ a+1 := by have hf := hfour rfl; omega
          apply le_antisymm
          · by_contra! h
            apply hn4
            exact (padicValNat_dvd_iff_le (by omega : a+1 ≠ 0)).mpr (by omega : 2 ≤ padicValNat 2 (a+1))
          · exact (padicValNat_dvd_iff_le (by omega : a+1 ≠ 0)).mp (by simpa using h2)
        have he := padicValNat.pow_two_sub_one ha hna hn heven
        omega
      · have he := padicValNat.pow_sub_pow (hp.odd_of_ne_two ht) ha hd hna hn
        simpa using he
    rw [diff_step ha, padicValNat.mul (pow_ne_zero _ (by omega)) (by omega), padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd hna, mul_zero, zero_add, hpow, ih]
    ring

end RadixTower
