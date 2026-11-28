import OMAStatements.S_oeis_a328202
import Mathlib.Tactic

/-!
# The truncated binomial row gcd

Every divisor of the truncated row gcd divides `n * (n - 1)`.
The factors supported on `n` and on `n - 1` divide the two full
interior row gcds, with the second divisibility following by induction
using Pascal's identity. Ram's theorem identifies each full row gcd.
-/

open OMA.S_oeis_a328202

private def fullGcd (n : ℕ) : ℕ := (Finset.Icc 1 (n - 1)).gcd n.choose

private theorem fullGcd_eq {n : ℕ} (hn : 1 < n) : fullGcd n = primePowerBase n := by
  classical
  unfold primePowerBase fullGcd
  split
  · exact Choose.gcd_choose_eq_minFac_of_isPrimePow ‹IsPrimePow n›
  · exact Choose.gcd_choose_eq_one_of_not_isPrimePow hn ‹¬ IsPrimePow n›

private theorem fullGcd_dvd_self {n : ℕ} (hn : 1 < n) : fullGcd n ∣ n := by
  simpa only [Nat.choose_one_right, fullGcd] using
    (Finset.gcd_dvd (f := n.choose) (s := Finset.Icc 1 (n - 1))
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

private theorem dvd_choose_of_dvd_truncated {m n k : ℕ} (h : m ∣ truncatedGcd n)
    (hk₁ : 2 ≤ k) (hk₂ : k ≤ n - 2) : m ∣ n.choose k :=
  Finset.dvd_gcd_iff.mp h k (Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩)

private theorem dvd_full_current {m n : ℕ} (h₁ : m ∣ truncatedGcd n) (h₂ : m ∣ n)
    (hn : 4 ≤ n) : m ∣ fullGcd n := by
  apply Finset.dvd_gcd
  intro k hk
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  by_cases hleft : k = 1
  · simpa [hleft] using h₂
  by_cases hright : k = n - 1
  · rw [hright, Nat.choose_symm (show 1 ≤ n by omega), Nat.choose_one_right]
    exact h₂
  exact dvd_choose_of_dvd_truncated h₁ (by omega) (by omega)

private theorem dvd_full_previous {m n : ℕ} (h₁ : m ∣ truncatedGcd (n + 1)) (h₂ : m ∣ n) :
    m ∣ fullGcd n := by
  apply Finset.dvd_gcd
  suffices hstep : ∀ k : ℕ, k + 1 ≤ n - 1 → m ∣ n.choose (k + 1) by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
    simpa [Nat.sub_add_cancel hk₁] using hstep (k - 1) (by omega)
  intro k
  induction k with
  | zero =>
    intro _
    simpa using h₂
  | succ k ih =>
    intro hk
    have hk' : k + 2 ≤ (n + 1) - 2 := by omega
    have hp := dvd_choose_of_dvd_truncated h₁ (k := k + 2) (by omega) hk'
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_succ'] at hp
    have hd := Nat.dvd_sub hp (ih (by omega))
    simpa only [Nat.add_sub_cancel_left] using hd

private theorem fullGcd_dvd_next (n : ℕ) : fullGcd n ∣ truncatedGcd (n + 1) := by
  apply Finset.dvd_gcd
  intro k hk
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  have hleft : k - 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hright : k ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hp := Nat.dvd_add (Finset.gcd_dvd (f := n.choose) hleft)
    (Finset.gcd_dvd (f := n.choose) hright)
  rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.choose_succ_succ',
    Nat.sub_add_cancel (show 1 ≤ k by omega)]
  exact hp

private theorem fullGcd_dvd_truncated (n : ℕ) : fullGcd n ∣ truncatedGcd n := by
  apply Finset.dvd_gcd
  intro k hk
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  exact Finset.gcd_dvd (f := n.choose) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private theorem truncatedGcd_eq_fullGcd_mul (n : ℕ) (hn : 3 ≤ n) :
    truncatedGcd (n + 1) = fullGcd (n + 1) * fullGcd n := by
  have hcop : (n + 1).Coprime n := by simp
  have hd : truncatedGcd (n + 1) ∣ (n + 1).choose 2 :=
    dvd_choose_of_dvd_truncated dvd_rfl le_rfl (by omega)
  have htwo : (n + 1).choose 2 * 2 = (n + 1) * n := by
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n 1).symm
  have hprod : truncatedGcd (n + 1) ∣ (n + 1) * n := by
    rw [← htwo]
    exact hd.trans (dvd_mul_right _ _)
  have hsplit := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hprod
  apply Nat.dvd_antisymm
  · rw [← hsplit]
    exact Nat.mul_dvd_mul
      (dvd_full_current (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (by omega))
      (dvd_full_previous (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  · have hc := hcop.coprime_dvd_left (fullGcd_dvd_self (show 1 < n + 1 by omega))
    have hc' := hc.coprime_dvd_right (fullGcd_dvd_self (show 1 < n by omega))
    exact hc'.mul_dvd_of_dvd_of_dvd (fullGcd_dvd_truncated _) (fullGcd_dvd_next _)

/-- Jon Maiga's conjecture for all indices in A328202. -/
private theorem formula (n : ℕ) (hn : 4 ≤ n) :
    truncatedGcd n = primePowerBase n * primePowerBase (n - 1) := by
  have hp := truncatedGcd_eq_fullGcd_mul (n - 1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega), fullGcd_eq (show 1 < n by omega),
    fullGcd_eq (show 1 < n - 1 by omega)] at hp
  exact hp


private theorem primePowerBase_dvd (n : ℕ) : primePowerBase n ∣ n := by
  classical
  unfold primePowerBase
  split
  · exact Nat.minFac_dvd n
  · exact one_dvd n

private theorem primePowerBase_pow {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    primePowerBase (p ^ r) = p := by
  classical
  have hpp : IsPrimePow (p ^ r) := (isPrimePow_nat_iff _).mpr ⟨p, r, hp, hr, rfl⟩
  rw [primePowerBase, if_pos hpp]
  have hmin := Nat.minFac_prime_iff.mpr hpp.ne_one
  exact (Nat.prime_dvd_prime_iff_eq hmin hp).mp
    (hmin.dvd_of_dvd_pow (Nat.minFac_dvd _))

private theorem even_pow_prime_base {p r : ℕ} (hp : p.Prime) (h : 2 ∣ p ^ r) :
    p = 2 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h)).symm

private theorem exp_eq_one_of_lt_double {p r n : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hpow : p ^ r ≤ n) (hlt : n < 2 * p) : r = 1 := by
  by_contra hne
  have hsq : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
  have hp2 := hp.two_le
  have hle : 2 * p ≤ p ^ 2 := by nlinarith
  omega

/-- Robert Israel's conjecture on when the A328202 value exceeds its index. -/
private theorem exceeds_index (n : ℕ) (hn : 4 ≤ n) :
    n < truncatedGcd n ↔
      (∃ k : ℕ, n.Prime ∧ n = Nat.fermatNumber k) ∨
        (∃ k : ℕ, (n - 1).Prime ∧ n = 2 ^ k) := by
  classical
  rw [formula n hn]
  constructor
  · intro h
    have hnpp : IsPrimePow n := by
      by_contra hnot
      rw [primePowerBase, if_neg hnot, one_mul] at h
      have hle := Nat.le_of_dvd (show 0 < n - 1 by omega) (primePowerBase_dvd (n - 1))
      omega
    have hmpp : IsPrimePow (n - 1) := by
      by_contra hnot
      have hbase : primePowerBase (n - 1) = 1 := by simp [primePowerBase, hnot]
      rw [hbase, mul_one] at h
      have hle := Nat.le_of_dvd (show 0 < n by omega) (primePowerBase_dvd n)
      omega
    obtain ⟨p, r, hp, hr, hnp⟩ := (isPrimePow_nat_iff _).mp hnpp
    obtain ⟨q, s, hq, hs, hmq⟩ := (isPrimePow_nat_iff _).mp hmpp
    have hbase₁ : primePowerBase n = p := by simpa [← hnp] using primePowerBase_pow hp hr
    have hbase₂ : primePowerBase (n - 1) = q := by
      simpa [← hmq] using primePowerBase_pow hq hs
    rw [hbase₁, hbase₂] at h
    by_cases he : 2 ∣ n
    · right
      have hp2 : p = 2 := even_pow_prime_base hp (hnp.symm ▸ he)
      rw [hp2] at h hnp
      have hsq : s = 1 := exp_eq_one_of_lt_double hq hs (by omega) h
      have hq' : (n - 1).Prime := by
        rw [← hmq, hsq, pow_one]
        exact hq
      exact ⟨r, hq', hnp.symm⟩
    · left
      have he' : 2 ∣ n - 1 := by omega
      have hq2 : q = 2 := even_pow_prime_base hq (hmq.symm ▸ he')
      rw [hq2] at h hmq
      have hrp : r = 1 := exp_eq_one_of_lt_double hp hr hnp.le (by omega)
      have hprime : n.Prime := by
        rw [← hnp, hrp, pow_one]
        exact hp
      have hnf : n = 2 ^ s + 1 := by omega
      obtain ⟨k, hk⟩ := Nat.pow_of_pow_add_prime (a := 2) (by decide) hs.ne' (hnf ▸ hprime)
      exact ⟨k, hprime, by simpa [Nat.fermatNumber, hk] using hnf⟩
  · intro h
    rcases h with ⟨k, hp, hnF⟩ | ⟨k, hp, hnM⟩
    · have hnprev : n - 1 = 2 ^ (2 ^ k) := by
        simp [hnF, Nat.fermatNumber]
      have hbase₁ : primePowerBase n = n := by
        simpa using primePowerBase_pow hp (r := 1) (by decide)
      have hbase₂ : primePowerBase (n - 1) = 2 := by
        rw [hnprev]
        exact primePowerBase_pow Nat.prime_two (pow_pos (by decide) _)
      rw [hbase₁, hbase₂]
      omega
    · have hk : 0 < k := by
        by_contra! hz
        interval_cases k
        simp at hnM
        omega
      have hbase₁ : primePowerBase n = 2 := by
        rw [hnM]
        exact primePowerBase_pow Nat.prime_two hk
      have hbase₂ : primePowerBase (n - 1) = n - 1 := by
        simpa using primePowerBase_pow hp (r := 1) (by decide)
      rw [hbase₁, hbase₂]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a328202.main := by
  intro n hn
  exact ⟨formula n hn, exceeds_index n hn⟩
