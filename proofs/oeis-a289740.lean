import OMAStatements.S_oeis_a289740
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
A289740. An additive Fourier estimate bounds all primes above 1302.
For smaller primes, modular exponent certificates check the finitely many
cases. The certificate rows can be independently generated and validated
using generate-certificate.py in the accompanying research package.
-/

open Finset Polynomial
open scoped BigOperators

namespace A289740

variable (p : ℕ) [Fact p.Prime]

private noncomputable def F (t : ZMod p) : ℂ :=
  ∑ x : ZMod p, ZMod.stdAddChar (t * x ^ 6)

private lemma ortho (a : ZMod p) :
    ∑ t : ZMod p, ZMod.stdAddChar (t * a) = if a = 0 then (p : ℂ) else 0 := by
  simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar p)

private lemma F_zero : F p 0 = (p : ℂ) := by
  simp [F, ZMod.card]

private lemma F_mul_pow (t u : ZMod p) (hu : u ≠ 0) :
    F p (t * u ^ 6) = F p t := by
  unfold F
  let e := Equiv.mulLeft₀ u hu
  apply Fintype.sum_equiv e
  intro x
  change ZMod.stdAddChar ((t * u ^ 6) * x ^ 6) = ZMod.stdAddChar (t * (u * x) ^ 6)
  rw [mul_pow, mul_assoc]

private lemma fiber_bound (a : ZMod p) :
    #{x : ZMod p | x ^ 6 = a} ≤ 6 := by
  classical
  let P : (ZMod p)[X] := X ^ 6 - C a
  calc
    #{x : ZMod p | x ^ 6 = a} = P.roots.toFinset.card := by
      congr 1
      ext x
      change (x ∈ univ.filter (fun x : ZMod p => x ^ 6 = a)) ↔
        x ∈ (X ^ 6 - C a : (ZMod p)[X]).roots.toFinset
      simp [Polynomial.X_pow_sub_C_ne_zero (by decide : 0 < (6 : ℕ)), sub_eq_zero]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ 6 := Polynomial.card_roots_X_pow_sub_C (by decide) a

private def im (t : ZMod p) : Finset (ZMod p) :=
  (univ.erase 0).image fun u => t * u ^ 6

private lemma im_card (t : ZMod p) (ht : t ≠ 0) :
    p - 1 ≤ 6 * (im p t).card := by
  classical
  have h (a : ZMod p) (ha : a ∈ im p t) :
      #{u ∈ (univ.erase 0 : Finset (ZMod p)) | t * u ^ 6 = a} ≤ 6 := by
    apply le_trans (Finset.card_le_card (t := {u : ZMod p | u ^ 6 = t⁻¹ * a}) ?_)
      (fiber_bound p _)
    intro u hu
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have he := (mem_filter.mp hu).2
    rw [← he, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  have hc := Finset.card_le_mul_card_image (f := fun u : ZMod p => t * u ^ 6)
    (univ.erase 0) 6 h
  simpa [im, card_erase_of_mem (mem_univ (0 : ZMod p)), ZMod.card] using hc

private lemma F_equal_on_im (t w : ZMod p) (hw : w ∈ im p t) : F p w = F p t := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
  exact F_mul_pow p t u (ne_of_mem_erase hu)

private lemma pair_char (t x y : ZMod p) :
    ZMod.stdAddChar (t * x ^ 6) * star (ZMod.stdAddChar (t * y ^ 6)) =
      ZMod.stdAddChar (t * (x ^ 6 - y ^ 6)) := by
  have hR : 0 < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; exact (Fact.out : p.Prime).pos
  change _ * (starRingEnd ℂ) (ZMod.stdAddChar (t * y ^ 6)) = _
  rw [AddChar.starComp_apply hR, AddChar.inv_apply, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private lemma F_parseval_complex :
    ∑ t : ZMod p, F p t * star (F p t) =
      ∑ x : ZMod p, ∑ y : ZMod p, if x ^ 6 = y ^ 6 then (p : ℂ) else 0 := by
  unfold F
  simp_rw [star_sum, sum_mul, mul_sum, pair_char]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [ortho]
  simp [sub_eq_zero]

private lemma F_parseval_bound :
    ∑ t : ZMod p, ‖F p t‖ ^ 2 ≤ 6 * (p : ℝ) ^ 2 := by
  have h := congrArg Complex.re (F_parseval_complex p)
  have hstar (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    change (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.re_sum, hstar] at h
  rw [h]
  calc
    _ ≤ ∑ _x : ZMod p, 6 * (p : ℝ) := by
      refine sum_le_sum fun x hx => ?_
      simp only [apply_ite Complex.re, Complex.natCast_re, Complex.zero_re, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      have hc : #{y : ZMod p | x ^ 6 = y ^ 6} ≤ 6 := by
        simpa only [eq_comm] using fiber_bound p (x ^ 6)
      gcongr
      exact_mod_cast hc
    _ = 6 * (p : ℝ) ^ 2 := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      ring


private lemma F_bound (hp : 1302 < p) (t : ZMod p) (ht : t ≠ 0) :
    ‖F p t‖ ≤ (100 / 601 : ℝ) * p := by
  have hc : 217 ≤ (im p t).card := by
    have hh := im_card p t ht
    omega
  have hs : ((im p t).card : ℝ) * ‖F p t‖ ^ 2 ≤ 6 * (p : ℝ) ^ 2 := by
    calc
      _ = ∑ w ∈ im p t, ‖F p w‖ ^ 2 := by
        rw [sum_congr rfl (fun w hw => congrArg (fun z : ℂ => ‖z‖ ^ 2)
          (F_equal_on_im p t w hw)), sum_const, nsmul_eq_mul]
      _ ≤ ∑ w : ZMod p, ‖F p w‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := F_parseval_bound p
  have hd : (217 : ℝ) * ‖F p t‖ ^ 2 ≤ 6 * (p : ℝ) ^ 2 := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)).trans hs
  have hsq : ‖F p t‖ ^ 2 ≤ ((100 / 601 : ℝ) * p) ^ 2 := by
    nlinarith [sq_nonneg (p : ℝ)]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq

private lemma char_product (t x y z a : ZMod p) :
    ZMod.stdAddChar (t * x ^ 6) * ZMod.stdAddChar (t * y ^ 6) *
      ZMod.stdAddChar (t * z ^ 6) * ZMod.stdAddChar (t * (-a)) =
    ZMod.stdAddChar (t * (x ^ 6 + y ^ 6 + z ^ 6 - a)) := by
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private lemma no_triples_sum_zero (a : ZMod p)
    (ha : ∀ x y z : ZMod p, x ^ 6 + y ^ 6 + z ^ 6 ≠ a) :
    ∑ t : ZMod p, F p t ^ 3 * ZMod.stdAddChar (t * (-a)) = 0 := by
  unfold F
  simp only [pow_three, sum_mul, mul_sum, ← mul_assoc, char_product]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun y _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun z _ => ?_
  rw [ortho, if_neg (sub_ne_zero.mpr (ha z y x))]

theorem all_large (hp : 1302 < p) (a : ZMod p) :
    ∃ x y z : ZMod p, x ^ 6 + y ^ 6 + z ^ 6 = a := by
  by_contra hn
  push Not at hn
  have hsum := no_triples_sum_zero p a hn
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), F_zero] at hsum
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, add_eq_zero_iff_eq_neg] at hsum
  have ht : (p : ℝ) ^ 3 ≤ ∑ t ∈ (univ.erase (0 : ZMod p)), ‖F p t‖ ^ 3 := by
    calc
      _ = ‖∑ t ∈ (univ.erase (0 : ZMod p)), F p t ^ 3 *
            ZMod.stdAddChar (t * (-a))‖ := by
        rw [hsum, norm_neg, norm_pow, Complex.norm_natCast]
      _ ≤ ∑ t ∈ (univ.erase (0 : ZMod p)), ‖F p t ^ 3 *
            ZMod.stdAddChar (t * (-a))‖ := norm_sum_le _ _
      _ = _ := by simp [norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe]
  have hb : ∑ t ∈ (univ.erase (0 : ZMod p)), ‖F p t‖ ^ 3 ≤
      ((100 / 601 : ℝ) * p) * (6 * (p : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ t ∈ (univ.erase (0 : ZMod p)), ((100 / 601 : ℝ) * p) * ‖F p t‖ ^ 2 := by
        refine sum_le_sum fun t ht => ?_
        rw [pow_succ, mul_comm (‖F p t‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right (F_bound p hp t (ne_of_mem_erase ht)) (sq_nonneg _)
      _ = ((100 / 601 : ℝ) * p) * (∑ t ∈ (univ.erase (0 : ZMod p)), ‖F p t‖ ^ 2) :=
        (mul_sum ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)).trans
          (F_parseval_bound p)
  have hpos : (0 : ℝ) < (p : ℝ) ^ 3 := by
    have : 0 < p := by omega
    positivity
  nlinarith [ht.trans hb]

end A289740

namespace A289740

private structure Certificate where
  generator : ℕ
  step : ℕ
  shift : ℕ
  divisors : List ℕ
  triples : List (ℕ × ℕ × ℕ)
  deriving Inhabited

private def tripleVal (w : ℕ × ℕ × ℕ) : ℕ :=
  w.1 ^ 6 + w.2.1 ^ 6 + w.2.2 ^ 6

private def checksOrder (p : ℕ) (c : Certificate) : Bool :=
  (c.divisors.prod == p - 1) &&
  c.divisors.all fun q => decide q.Prime && (c.generator ^ ((p - 1) / q) % p != 1)

private lemma prime_mem_of_dvd_prod {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (hp : ∀ r ∈ l, r.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r l ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hr | hrest
    · have he := (Nat.prime_dvd_prime_iff_eq hq (hp r (by simp))).mp hr
      simp [he]
    · exact List.mem_cons_of_mem r (ih (fun a ha => hp a (List.mem_cons_of_mem r ha)) hrest)


private def checksTriples (p : ℕ) (c : Certificate) : Bool :=
  (List.range c.step).all fun i =>
    tripleVal (c.triples[i]?.getD (0, 0, 0)) % p == c.generator ^ i % p

private def valid (p : ℕ) (c : Certificate) : Bool :=
  (c.generator ^ (p - 1) % p == 1) && checksOrder p c &&
    (0 < c.step) && (c.shift ^ 6 % p == c.generator ^ c.step % p) &&
    checksTriples p c

private lemma sound (p : ℕ) [Fact p.Prime] (c : Certificate) (hc : valid p c = true)
    (a : ZMod p) : ∃ x y z : ZMod p, x ^ 6 + y ^ 6 + z ^ 6 = a := by
  have hp : p.Prime := Fact.out
  have hn : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have : NeZero (p - 1) := ⟨ne_of_gt hn⟩
  by_cases ha : a = 0
  · exact ⟨0, 0, 0, by simp [ha]⟩
  simp only [valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hpow, hord⟩, hd⟩, hshift⟩, htriples⟩ := hc
  let g : ZMod p := c.generator
  have hgpow : g ^ (p - 1) = 1 := by
    have he := congrArg (fun n : ℕ => (n : ZMod p)) hpow
    simpa [g, ZMod.natCast_mod] using he
  have hgo : orderOf g = p - 1 := by
    refine orderOf_eq_of_pow_and_pow_div_prime hn hgpow fun q hq hqd he => ?_
    simp only [checksOrder, Bool.and_eq_true, beq_iff_eq] at hord
    have hall := List.all_eq_true.mp hord.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    have hqmem := prime_mem_of_dvd_prod hq c.divisors
      (fun r hr => (hall r hr).1)
      (by simpa only [hord.1] using hqd)
    have hb := (hall q hqmem).2
    have hm : c.generator ^ ((p - 1) / q) % p = 1 := by
      have hh : ((c.generator ^ ((p - 1) / q) : ℕ) : ZMod p).val = 1 := by
        simpa [g, ZMod.val_one] using congrArg ZMod.val he
      simpa only [ZMod.val_natCast] using hh
    simp [hm] at hb
  have hgp : IsPrimitiveRoot g (p - 1) := hgo ▸ IsPrimitiveRoot.orderOf g
  obtain ⟨i, _, hi⟩ := hgp.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
  let j := i % c.step
  let k := i / c.step
  let w := c.triples[j]?.getD (0, 0, 0)
  have he : tripleVal w % p = c.generator ^ j % p :=
    beq_iff_eq.mp (List.all_eq_true.mp htriples j (List.mem_range.mpr (Nat.mod_lt _ hd)))
  have hw : (w.1 : ZMod p) ^ 6 + (w.2.1 : ZMod p) ^ 6 + (w.2.2 : ZMod p) ^ 6 = g ^ j := by
    simpa [g, tripleVal, ZMod.natCast_mod] using congrArg (fun n : ℕ => (n : ZMod p)) he
  have hv : ((c.shift : ℕ) : ZMod p) ^ 6 = g ^ c.step := by
    simpa [g, ZMod.natCast_mod] using congrArg (fun n : ℕ => (n : ZMod p)) hshift
  let u : ZMod p := (c.shift : ZMod p) ^ k
  refine ⟨u * w.1, u * w.2.1, u * w.2.2, ?_⟩
  rw [mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, hw]
  have hu : u ^ 6 = g ^ (c.step * k) := by
    dsimp [u]
    rw [pow_right_comm, hv, ← pow_mul]
  rw [hu, ← pow_add, add_comm]
  simpa only [j, k, Nat.mod_add_div] using hi

theorem missing31 : ¬ ∃ x y z : ZMod 31, x ^ 6 + y ^ 6 + z ^ 6 = 15 := by
  decide +kernel

private def table : List (ℕ × Certificate) := [
  (37, ⟨2, 6, 2, [2, 2, 3, 3], [(0, 1, 0), (1, 1, 0), (3, 3, 3), (6, 9, 6), (2, 3, 0), (5, 9, 5)]⟩),
  (41, ⟨6, 2, 29, [2, 2, 2, 5], [(0, 1, 0), (1, 15, 0)]⟩),
  (43, ⟨3, 6, 3, [2, 3, 7], [(0, 1, 0), (4, 10, 0), (3, 4, 0), (4, 5, 0), (2, 5, 1), (4, 5, 1)]⟩),
  (47, ⟨5, 2, 8, [2, 23], [(0, 1, 0), (1, 21, 0)]⟩),
  (53, ⟨2, 2, 35, [2, 2, 13], [(0, 1, 0), (1, 1, 0)]⟩),
  (59, ⟨2, 2, 21, [2, 29], [(0, 1, 0), (1, 1, 0)]⟩),
  (61, ⟨2, 6, 2, [2, 2, 3, 5], [(0, 1, 0), (1, 1, 0), (1, 2, 0), (4, 11, 0), (11, 16, 3), (6, 7, 0)]⟩),
  (67, ⟨2, 6, 2, [2, 3, 11], [(0, 1, 0), (1, 1, 0), (4, 12, 0), (3, 17, 1), (1, 17, 0), (3, 8, 0)]⟩),
  (71, ⟨7, 2, 4, [2, 5, 7], [(0, 1, 0), (1, 9, 0)]⟩),
  (73, ⟨5, 6, 5, [2, 2, 2, 3, 3], [(0, 1, 0), (4, 11, 0), (1, 14, 0), (5, 13, 0), (12, 13, 0), (6, 13, 1)]⟩),
  (79, ⟨3, 6, 3, [2, 3, 13], [(0, 1, 0), (2, 3, 0), (1, 9, 0), (3, 9, 1), (1, 1, 0), (2, 12, 0)]⟩),
  (83, ⟨2, 2, 33, [2, 41], [(0, 1, 0), (1, 1, 0)]⟩),
  (89, ⟨3, 2, 60, [2, 2, 2, 11], [(0, 1, 0), (1, 4, 0)]⟩),
  (97, ⟨5, 6, 5, [2, 2, 2, 2, 2, 3], [(0, 1, 0), (9, 10, 0), (9, 18, 0), (1, 10, 0), (26, 26, 0), (4, 6, 0)]⟩),
  (101, ⟨2, 2, 75, [2, 2, 5, 5], [(0, 1, 0), (1, 1, 0)]⟩),
  (103, ⟨5, 6, 5, [2, 3, 17], [(0, 1, 0), (3, 6, 0), (2, 2, 0), (2, 15, 0), (10, 17, 0), (1, 17, 0)]⟩),
  (107, ⟨2, 2, 101, [2, 53], [(0, 1, 0), (1, 1, 0)]⟩),
  (109, ⟨6, 6, 6, [2, 2, 3, 3, 3], [(0, 1, 0), (1, 6, 1), (4, 18, 0), (2, 30, 0), (4, 10, 0), (2, 18, 0)]⟩),
  (113, ⟨3, 2, 80, [2, 2, 2, 2, 7], [(0, 1, 0), (1, 9, 0)]⟩),
  (127, ⟨3, 6, 3, [2, 3, 3, 7], [(0, 1, 0), (1, 10, 0), (1, 16, 0), (4, 15, 0), (9, 16, 0), (8, 18, 0)]⟩),
  (131, ⟨2, 2, 77, [2, 5, 13], [(0, 1, 0), (1, 1, 0)]⟩),
  (137, ⟨3, 2, 108, [2, 2, 2, 17], [(0, 1, 0), (1, 57, 0)]⟩),
  (139, ⟨2, 6, 2, [2, 3, 23], [(0, 1, 0), (1, 1, 0), (2, 31, 0), (1, 11, 1), (2, 6, 0), (4, 22, 0)]⟩),
  (149, ⟨2, 2, 79, [2, 2, 37], [(0, 1, 0), (1, 1, 0)]⟩),
  (151, ⟨6, 6, 6, [2, 3, 5, 5], [(0, 1, 0), (6, 20, 0), (2, 39, 0), (1, 2, 0), (6, 15, 0), (6, 10, 0)]⟩),
  (157, ⟨5, 6, 5, [2, 2, 3, 13], [(0, 1, 0), (1, 21, 0), (2, 15, 0), (4, 8, 0), (1, 9, 0), (1, 32, 0)]⟩),
  (163, ⟨2, 6, 2, [2, 3, 3, 3, 3], [(0, 1, 0), (1, 1, 0), (4, 24, 0), (4, 12, 0), (2, 16, 0), (8, 18, 0)]⟩),
  (167, ⟨5, 2, 11, [2, 83], [(0, 1, 0), (1, 10, 0)]⟩),
  (173, ⟨2, 2, 12, [2, 2, 43], [(0, 1, 0), (1, 1, 0)]⟩),
  (179, ⟨2, 2, 121, [2, 89], [(0, 1, 0), (1, 1, 0)]⟩),
  (181, ⟨2, 6, 2, [2, 2, 3, 3, 5], [(0, 1, 0), (1, 1, 0), (3, 7, 0), (2, 27, 0), (2, 17, 0), (3, 12, 0)]⟩),
  (191, ⟨19, 2, 92, [2, 5, 19], [(0, 1, 0), (1, 42, 0)]⟩),
  (193, ⟨5, 6, 5, [2, 2, 2, 2, 2, 2, 3], [(0, 1, 0), (11, 28, 0), (1, 17, 0), (1, 22, 0), (4, 56, 0), (2, 24, 0)]⟩),
  (197, ⟨2, 2, 176, [2, 2, 7, 7], [(0, 1, 0), (1, 1, 0)]⟩),
  (199, ⟨3, 6, 3, [2, 3, 3, 11], [(0, 1, 0), (11, 18, 0), (1, 20, 0), (5, 16, 0), (11, 42, 0), (3, 9, 0)]⟩),
  (211, ⟨2, 6, 2, [2, 3, 5, 7], [(0, 1, 0), (1, 1, 0), (2, 39, 0), (3, 12, 0), (5, 11, 0), (7, 25, 0)]⟩),
  (223, ⟨3, 6, 3, [2, 3, 37], [(0, 1, 0), (1, 25, 0), (1, 15, 0), (5, 36, 2), (2, 19, 0), (7, 20, 0)]⟩),
  (227, ⟨2, 2, 141, [2, 113], [(0, 1, 0), (1, 1, 0)]⟩),
  (229, ⟨6, 6, 6, [2, 2, 3, 19], [(0, 1, 0), (11, 16, 0), (5, 31, 0), (7, 57, 0), (8, 31, 0), (1, 16, 0)]⟩),
  (233, ⟨3, 2, 198, [2, 2, 2, 29], [(0, 1, 0), (1, 32, 0)]⟩),
  (239, ⟨7, 2, 30, [2, 7, 17], [(0, 1, 0), (1, 23, 0)]⟩),
  (241, ⟨7, 6, 7, [2, 2, 2, 2, 3, 5], [(0, 1, 0), (1, 3, 0), (1, 26, 0), (6, 28, 0), (4, 38, 0), (1, 8, 0)]⟩),
  (251, ⟨6, 2, 225, [2, 5, 5, 5], [(0, 1, 0), (1, 100, 0)]⟩),
  (257, ⟨3, 2, 110, [2, 2, 2, 2, 2, 2, 2, 2], [(0, 1, 0), (1, 121, 0)]⟩),
  (263, ⟨5, 2, 95, [2, 131], [(0, 1, 0), (1, 126, 0)]⟩),
  (269, ⟨2, 2, 85, [2, 2, 67], [(0, 1, 0), (1, 1, 0)]⟩),
  (271, ⟨6, 6, 6, [2, 3, 3, 3, 5], [(0, 1, 0), (3, 31, 0), (1, 7, 0), (4, 42, 0), (2, 16, 0), (1, 3, 0)]⟩),
  (277, ⟨5, 6, 5, [2, 2, 3, 23], [(0, 1, 0), (1, 56, 0), (4, 13, 0), (7, 7, 0), (9, 51, 0), (15, 46, 0)]⟩),
  (281, ⟨3, 2, 266, [2, 2, 2, 5, 7], [(0, 1, 0), (1, 20, 0)]⟩),
  (283, ⟨3, 6, 3, [2, 3, 47], [(0, 1, 0), (4, 18, 0), (4, 15, 0), (5, 9, 0), (4, 60, 0), (11, 79, 0)]⟩),
  (293, ⟨2, 2, 248, [2, 2, 73], [(0, 1, 0), (1, 1, 0)]⟩),
  (307, ⟨5, 6, 5, [2, 3, 3, 17], [(0, 1, 0), (1, 15, 0), (1, 9, 0), (9, 10, 0), (6, 39, 0), (1, 14, 0)]⟩),
  (311, ⟨17, 2, 292, [2, 5, 31], [(0, 1, 0), (1, 152, 0)]⟩),
  (313, ⟨10, 6, 10, [2, 2, 2, 3, 13], [(0, 1, 0), (5, 23, 0), (2, 13, 0), (12, 59, 0), (6, 10, 0), (1, 84, 0)]⟩),
  (317, ⟨2, 2, 56, [2, 2, 79], [(0, 1, 0), (1, 1, 0)]⟩),
  (331, ⟨3, 6, 3, [2, 3, 5, 11], [(0, 1, 0), (2, 80, 0), (4, 67, 0), (7, 49, 0), (1, 89, 0), (6, 60, 0)]⟩),
  (337, ⟨10, 6, 10, [2, 2, 2, 2, 3, 7], [(0, 1, 0), (4, 8, 0), (2, 7, 0), (7, 51, 0), (1, 40, 0), (8, 51, 0)]⟩),
  (347, ⟨2, 2, 149, [2, 173], [(0, 1, 0), (1, 1, 0)]⟩),
  (349, ⟨2, 6, 2, [2, 2, 3, 29], [(0, 1, 0), (1, 1, 0), (2, 12, 0), (4, 33, 0), (2, 70, 0), (1, 3, 0)]⟩),
  (353, ⟨3, 2, 239, [2, 2, 2, 2, 2, 11], [(0, 1, 0), (1, 113, 0)]⟩),
  (359, ⟨7, 2, 41, [2, 179], [(0, 1, 0), (1, 42, 0)]⟩),
  (367, ⟨6, 6, 6, [2, 3, 61], [(0, 1, 0), (7, 14, 0), (16, 77, 0), (7, 36, 0), (3, 23, 0), (3, 54, 0)]⟩),
  (373, ⟨2, 6, 2, [2, 2, 3, 31], [(0, 1, 0), (1, 1, 0), (6, 87, 0), (1, 43, 0), (8, 40, 0), (1, 6, 0)]⟩),
  (379, ⟨2, 6, 2, [2, 3, 3, 3, 7], [(0, 1, 0), (1, 1, 0), (3, 71, 0), (3, 34, 0), (2, 114, 0), (13, 100, 0)]⟩),
  (383, ⟨5, 2, 195, [2, 191], [(0, 1, 0), (1, 143, 0)]⟩),
  (389, ⟨2, 2, 338, [2, 2, 97], [(0, 1, 0), (1, 1, 0)]⟩),
  (397, ⟨5, 6, 5, [2, 2, 3, 3, 11], [(0, 1, 0), (1, 53, 0), (8, 15, 0), (1, 8, 0), (9, 33, 0), (21, 76, 0)]⟩),
  (401, ⟨3, 2, 97, [2, 2, 2, 2, 5, 5], [(0, 1, 0), (1, 163, 0)]⟩),
  (409, ⟨21, 6, 21, [2, 2, 2, 3, 17], [(0, 1, 0), (20, 89, 0), (3, 26, 0), (1, 96, 0), (4, 13, 0), (7, 40, 0)]⟩),
  (419, ⟨2, 2, 198, [2, 11, 19], [(0, 1, 0), (1, 1, 0)]⟩),
  (421, ⟨2, 6, 2, [2, 2, 3, 5, 7], [(0, 1, 0), (1, 1, 0), (2, 91, 0), (1, 37, 0), (2, 47, 0), (23, 47, 0)]⟩),
  (431, ⟨7, 2, 294, [2, 5, 43], [(0, 1, 0), (1, 143, 0)]⟩),
  (433, ⟨5, 6, 5, [2, 2, 2, 2, 3, 3, 3], [(0, 1, 0), (1, 33, 0), (6, 84, 0), (4, 95, 0), (2, 40, 0), (11, 75, 0)]⟩),
  (439, ⟨15, 6, 15, [2, 3, 73], [(0, 1, 0), (1, 124, 0), (1, 81, 0), (14, 50, 0), (6, 73, 0), (1, 119, 0)]⟩),
  (443, ⟨2, 2, 432, [2, 13, 17], [(0, 1, 0), (1, 1, 0)]⟩),
  (449, ⟨3, 2, 407, [2, 2, 2, 2, 2, 2, 7], [(0, 1, 0), (1, 117, 0)]⟩),
  (457, ⟨13, 6, 13, [2, 2, 2, 3, 19], [(0, 1, 0), (11, 49, 0), (1, 84, 0), (12, 125, 0), (6, 54, 0), (47, 80, 0)]⟩),
  (461, ⟨2, 2, 426, [2, 2, 5, 23], [(0, 1, 0), (1, 1, 0)]⟩),
  (463, ⟨3, 6, 3, [2, 3, 7, 11], [(0, 1, 0), (5, 140, 0), (1, 96, 0), (5, 71, 0), (7, 13, 0), (1, 75, 0)]⟩),
  (467, ⟨2, 2, 381, [2, 233], [(0, 1, 0), (1, 1, 0)]⟩),
  (479, ⟨13, 2, 194, [2, 239], [(0, 1, 0), (1, 118, 0)]⟩),
  (487, ⟨3, 6, 3, [2, 3, 3, 3, 3, 3], [(0, 1, 0), (10, 27, 0), (1, 91, 0), (2, 36, 0), (9, 38, 0), (1, 3, 0)]⟩),
  (491, ⟨2, 2, 107, [2, 5, 7, 7], [(0, 1, 0), (1, 1, 0)]⟩),
  (499, ⟨7, 6, 7, [2, 3, 83], [(0, 1, 0), (1, 9, 0), (4, 69, 0), (2, 102, 0), (5, 6, 0), (3, 113, 0)]⟩),
  (503, ⟨5, 2, 121, [2, 251], [(0, 1, 0), (1, 141, 0)]⟩),
  (509, ⟨2, 2, 366, [2, 2, 127], [(0, 1, 0), (1, 1, 0)]⟩),
  (521, ⟨3, 2, 326, [2, 2, 2, 5, 13], [(0, 1, 0), (1, 15, 0)]⟩),
  (523, ⟨2, 6, 2, [2, 3, 3, 29], [(0, 1, 0), (1, 1, 0), (10, 40, 0), (5, 9, 0), (5, 101, 0), (12, 98, 0)]⟩),
  (541, ⟨2, 6, 2, [2, 2, 3, 3, 3, 5], [(0, 1, 0), (1, 1, 0), (10, 17, 0), (1, 13, 0), (1, 34, 0), (4, 98, 0)]⟩),
  (547, ⟨2, 6, 2, [2, 3, 7, 13], [(0, 1, 0), (1, 1, 0), (9, 50, 0), (21, 29, 0), (7, 30, 0), (11, 64, 0)]⟩),
  (557, ⟨2, 2, 465, [2, 2, 139], [(0, 1, 0), (1, 1, 0)]⟩),
  (563, ⟨2, 2, 318, [2, 281], [(0, 1, 0), (1, 1, 0)]⟩),
  (569, ⟨3, 2, 97, [2, 2, 2, 71], [(0, 1, 0), (1, 53, 0)]⟩),
  (571, ⟨3, 6, 3, [2, 3, 5, 19], [(0, 1, 0), (9, 102, 0), (4, 90, 0), (5, 164, 0), (41, 86, 0), (2, 10, 0)]⟩),
  (577, ⟨5, 6, 5, [2, 2, 2, 2, 2, 2, 3, 3], [(0, 1, 0), (2, 7, 0), (1, 9, 0), (3, 150, 0), (4, 107, 0), (3, 52, 0)]⟩),
  (587, ⟨2, 2, 30, [2, 293], [(0, 1, 0), (1, 1, 0)]⟩),
  (593, ⟨3, 2, 398, [2, 2, 2, 2, 37], [(0, 1, 0), (1, 68, 0)]⟩),
  (599, ⟨7, 2, 475, [2, 13, 23], [(0, 1, 0), (1, 189, 0)]⟩),
  (601, ⟨7, 6, 7, [2, 2, 2, 3, 5, 5], [(0, 1, 0), (5, 81, 0), (9, 40, 0), (4, 7, 0), (1, 131, 0), (4, 28, 0)]⟩),
  (607, ⟨3, 6, 3, [2, 3, 101], [(0, 1, 0), (10, 125, 0), (1, 71, 0), (1, 82, 0), (12, 37, 0), (1, 99, 0)]⟩),
  (613, ⟨2, 6, 2, [2, 2, 3, 3, 17], [(0, 1, 0), (1, 1, 0), (1, 173, 0), (21, 26, 0), (3, 127, 0), (3, 44, 0)]⟩),
  (617, ⟨3, 2, 227, [2, 2, 2, 7, 11], [(0, 1, 0), (1, 144, 0)]⟩),
  (619, ⟨2, 6, 2, [2, 3, 103], [(0, 1, 0), (1, 1, 0), (2, 74, 0), (13, 34, 0), (13, 62, 0), (1, 18, 0)]⟩),
  (631, ⟨3, 6, 3, [2, 3, 3, 5, 7], [(0, 1, 0), (5, 137, 0), (1, 94, 0), (5, 136, 0), (8, 97, 0), (1, 79, 0)]⟩),
  (641, ⟨3, 2, 165, [2, 2, 2, 2, 2, 2, 2, 5], [(0, 1, 0), (1, 61, 0)]⟩),
  (643, ⟨11, 6, 11, [2, 3, 107], [(0, 1, 0), (1, 93, 0), (5, 23, 0), (25, 88, 0), (4, 111, 0), (3, 143, 0)]⟩),
  (647, ⟨5, 2, 434, [2, 17, 19], [(0, 1, 0), (1, 298, 0)]⟩),
  (653, ⟨2, 2, 528, [2, 2, 163], [(0, 1, 0), (1, 1, 0)]⟩),
  (659, ⟨2, 2, 282, [2, 7, 47], [(0, 1, 0), (1, 1, 0)]⟩),
  (661, ⟨2, 6, 2, [2, 2, 3, 5, 11], [(0, 1, 0), (1, 1, 0), (1, 137, 0), (2, 24, 0), (5, 65, 0), (1, 148, 0)]⟩),
  (673, ⟨5, 6, 5, [2, 2, 2, 2, 2, 3, 7], [(0, 1, 0), (4, 81, 0), (6, 101, 0), (11, 43, 0), (1, 72, 0), (3, 120, 0)]⟩),
  (677, ⟨2, 2, 443, [2, 2, 13, 13], [(0, 1, 0), (1, 1, 0)]⟩),
  (683, ⟨5, 2, 349, [2, 11, 31], [(0, 1, 0), (1, 16, 0)]⟩),
  (691, ⟨3, 6, 3, [2, 3, 5, 23], [(0, 1, 0), (5, 20, 0), (8, 154, 0), (6, 6, 0), (1, 26, 0), (2, 7, 0)]⟩),
  (701, ⟨2, 2, 416, [2, 2, 5, 5, 7], [(0, 1, 0), (1, 1, 0)]⟩),
  (709, ⟨2, 6, 2, [2, 2, 3, 59], [(0, 1, 0), (1, 1, 0), (11, 23, 0), (3, 20, 0), (19, 79, 0), (3, 195, 0)]⟩),
  (719, ⟨11, 2, 627, [2, 359], [(0, 1, 0), (1, 3, 0)]⟩),
  (727, ⟨5, 6, 5, [2, 3, 11, 11], [(0, 1, 0), (1, 9, 0), (3, 30, 0), (3, 107, 0), (7, 30, 0), (10, 136, 0)]⟩),
  (733, ⟨6, 6, 6, [2, 2, 3, 61], [(0, 1, 0), (2, 23, 0), (3, 63, 0), (3, 53, 0), (8, 218, 0), (10, 52, 0)]⟩),
  (739, ⟨3, 6, 3, [2, 3, 3, 41], [(0, 1, 0), (2, 158, 0), (5, 128, 0), (1, 110, 0), (1, 91, 0), (17, 114, 0)]⟩),
  (743, ⟨5, 2, 269, [2, 7, 53], [(0, 1, 0), (1, 114, 0)]⟩),
  (751, ⟨3, 6, 3, [2, 3, 5, 5, 5], [(0, 1, 0), (11, 121, 0), (1, 12, 0), (1, 90, 0), (1, 80, 0), (2, 86, 0)]⟩),
  (757, ⟨2, 6, 2, [2, 2, 3, 3, 3, 7], [(0, 1, 0), (1, 1, 0), (1, 10, 0), (8, 52, 0), (20, 92, 0), (5, 65, 0)]⟩),
  (761, ⟨6, 2, 22, [2, 2, 2, 5, 19], [(0, 1, 0), (1, 298, 0)]⟩),
  (769, ⟨11, 6, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3], [(0, 1, 0), (8, 110, 0), (2, 223, 0), (4, 144, 0), (5, 11, 0), (5, 121, 0)]⟩),
  (773, ⟨2, 2, 421, [2, 2, 193], [(0, 1, 0), (1, 1, 0)]⟩),
  (787, ⟨2, 6, 2, [2, 3, 131], [(0, 1, 0), (1, 1, 0), (4, 66, 0), (10, 128, 0), (4, 53, 0), (1, 113, 0)]⟩),
  (797, ⟨2, 2, 230, [2, 2, 199], [(0, 1, 0), (1, 1, 0)]⟩),
  (809, ⟨3, 2, 60, [2, 2, 2, 101], [(0, 1, 0), (1, 110, 0)]⟩),
  (811, ⟨3, 6, 3, [2, 3, 3, 3, 3, 5], [(0, 1, 0), (4, 65, 0), (4, 79, 0), (4, 64, 0), (8, 114, 0), (9, 95, 0)]⟩),
  (821, ⟨2, 2, 581, [2, 2, 5, 41], [(0, 1, 0), (1, 1, 0)]⟩),
  (823, ⟨3, 6, 3, [2, 3, 137], [(0, 1, 0), (2, 158, 0), (1, 36, 0), (1, 129, 0), (6, 191, 0), (3, 143, 0)]⟩),
  (827, ⟨2, 2, 340, [2, 7, 59], [(0, 1, 0), (1, 1, 0)]⟩),
  (829, ⟨2, 6, 2, [2, 2, 3, 3, 23], [(0, 1, 0), (1, 1, 0), (25, 107, 0), (2, 96, 0), (1, 56, 0), (3, 84, 0)]⟩),
  (839, ⟨11, 2, 50, [2, 419], [(0, 1, 0), (1, 243, 0)]⟩),
  (853, ⟨2, 6, 2, [2, 2, 3, 71], [(0, 1, 0), (1, 1, 0), (1, 52, 0), (2, 75, 0), (4, 230, 0), (15, 261, 0)]⟩),
  (857, ⟨3, 2, 838, [2, 2, 2, 107], [(0, 1, 0), (1, 118, 0)]⟩),
  (859, ⟨2, 6, 2, [2, 3, 11, 13], [(0, 1, 0), (1, 1, 0), (2, 25, 0), (8, 203, 0), (2, 137, 0), (4, 81, 0)]⟩),
  (863, ⟨5, 2, 592, [2, 431], [(0, 1, 0), (1, 12, 0)]⟩),
  (877, ⟨2, 6, 2, [2, 2, 3, 73], [(0, 1, 0), (1, 1, 0), (5, 100, 0), (6, 54, 0), (2, 73, 0), (8, 145, 0)]⟩),
  (881, ⟨3, 2, 730, [2, 2, 2, 2, 5, 11], [(0, 1, 0), (1, 191, 0)]⟩),
  (883, ⟨2, 6, 2, [2, 3, 3, 7, 7], [(0, 1, 0), (1, 1, 0), (9, 90, 0), (4, 112, 0), (8, 114, 0), (1, 74, 0)]⟩),
  (887, ⟨5, 2, 616, [2, 443], [(0, 1, 0), (1, 242, 0)]⟩),
  (907, ⟨2, 6, 2, [2, 3, 151], [(0, 1, 0), (1, 1, 0), (13, 122, 0), (10, 93, 0), (1, 57, 0), (3, 185, 0)]⟩),
  (911, ⟨17, 2, 309, [2, 5, 7, 13], [(0, 1, 0), (1, 254, 0)]⟩),
  (919, ⟨7, 6, 7, [2, 3, 3, 3, 17], [(0, 1, 0), (6, 131, 0), (7, 163, 0), (42, 237, 0), (21, 22, 0), (8, 128, 0)]⟩),
  (929, ⟨3, 2, 820, [2, 2, 2, 2, 2, 29], [(0, 1, 0), (1, 401, 0)]⟩),
  (937, ⟨5, 6, 5, [2, 2, 2, 3, 3, 13], [(0, 1, 0), (8, 10, 0), (4, 72, 0), (1, 47, 0), (5, 53, 0), (7, 159, 0)]⟩),
  (941, ⟨2, 2, 681, [2, 2, 5, 47], [(0, 1, 0), (1, 1, 0)]⟩),
  (947, ⟨2, 2, 644, [2, 11, 43], [(0, 1, 0), (1, 1, 0)]⟩),
  (953, ⟨3, 2, 801, [2, 2, 2, 7, 17], [(0, 1, 0), (1, 295, 0)]⟩),
  (967, ⟨5, 6, 5, [2, 3, 7, 23], [(0, 1, 0), (7, 114, 0), (11, 44, 0), (9, 207, 0), (1, 112, 0), (3, 160, 0)]⟩),
  (971, ⟨6, 2, 953, [2, 5, 97], [(0, 1, 0), (1, 244, 0)]⟩),
  (977, ⟨3, 2, 826, [2, 2, 2, 2, 61], [(0, 1, 0), (1, 33, 0)]⟩),
  (983, ⟨5, 2, 130, [2, 491], [(0, 1, 0), (1, 17, 0)]⟩),
  (991, ⟨6, 6, 6, [2, 3, 3, 5, 11], [(0, 1, 0), (4, 117, 0), (14, 50, 0), (1, 162, 0), (1, 62, 0), (1, 25, 0)]⟩),
  (997, ⟨7, 6, 7, [2, 2, 3, 83], [(0, 1, 0), (7, 114, 0), (1, 50, 0), (2, 47, 0), (3, 156, 0), (4, 37, 0)]⟩),
  (1009, ⟨11, 6, 11, [2, 2, 2, 2, 3, 3, 7], [(0, 1, 0), (11, 109, 0), (17, 74, 0), (7, 47, 0), (9, 184, 0), (6, 14, 0)]⟩),
  (1013, ⟨3, 2, 976, [2, 2, 11, 23], [(0, 1, 0), (3, 403, 0)]⟩),
  (1019, ⟨2, 2, 234, [2, 509], [(0, 1, 0), (1, 1, 0)]⟩),
  (1021, ⟨10, 6, 10, [2, 2, 3, 5, 17], [(0, 1, 0), (1, 251, 0), (2, 90, 0), (2, 92, 0), (31, 204, 0), (3, 7, 0)]⟩),
  (1031, ⟨14, 2, 261, [2, 5, 103], [(0, 1, 0), (1, 367, 0)]⟩),
  (1033, ⟨5, 6, 5, [2, 2, 2, 3, 43], [(0, 1, 0), (6, 187, 0), (4, 203, 0), (2, 203, 0), (4, 72, 0), (2, 19, 0)]⟩),
  (1039, ⟨3, 6, 3, [2, 3, 173], [(0, 1, 0), (2, 42, 0), (1, 115, 0), (1, 28, 0), (9, 270, 0), (1, 7, 0)]⟩),
  (1049, ⟨3, 2, 717, [2, 2, 2, 131], [(0, 1, 0), (1, 265, 0)]⟩),
  (1051, ⟨7, 6, 7, [2, 3, 5, 5, 7], [(0, 1, 0), (7, 142, 0), (2, 37, 0), (1, 56, 0), (6, 15, 0), (4, 92, 0)]⟩),
  (1061, ⟨2, 2, 950, [2, 2, 5, 53], [(0, 1, 0), (1, 1, 0)]⟩),
  (1063, ⟨3, 6, 3, [2, 3, 3, 59], [(0, 1, 0), (4, 154, 0), (1, 122, 0), (21, 119, 0), (2, 12, 0), (1, 147, 0)]⟩),
  (1069, ⟨6, 6, 6, [2, 2, 3, 89], [(0, 1, 0), (22, 204, 0), (22, 170, 0), (6, 129, 0), (2, 140, 0), (4, 51, 0)]⟩),
  (1087, ⟨3, 6, 3, [2, 3, 181], [(0, 1, 0), (3, 183, 0), (1, 33, 0), (2, 32, 0), (2, 129, 0), (8, 201, 0)]⟩),
  (1091, ⟨2, 2, 629, [2, 5, 109], [(0, 1, 0), (1, 1, 0)]⟩),
  (1093, ⟨5, 6, 5, [2, 2, 3, 7, 13], [(0, 1, 0), (1, 206, 0), (3, 199, 0), (1, 192, 0), (4, 11, 0), (3, 219, 0)]⟩),
  (1097, ⟨3, 2, 1084, [2, 2, 2, 137], [(0, 1, 0), (1, 68, 0)]⟩),
  (1103, ⟨5, 2, 880, [2, 19, 29], [(0, 1, 0), (1, 79, 0)]⟩),
  (1109, ⟨2, 2, 627, [2, 2, 277], [(0, 1, 0), (1, 1, 0)]⟩),
  (1117, ⟨2, 6, 2, [2, 2, 3, 3, 31], [(0, 1, 0), (1, 1, 0), (1, 30, 0), (8, 246, 0), (3, 160, 0), (4, 160, 0)]⟩),
  (1123, ⟨2, 6, 2, [2, 3, 11, 17], [(0, 1, 0), (1, 1, 0), (10, 74, 0), (1, 49, 0), (2, 154, 0), (6, 29, 0)]⟩),
  (1129, ⟨11, 6, 11, [2, 2, 2, 3, 47], [(0, 1, 0), (26, 133, 0), (7, 104, 0), (4, 141, 0), (8, 68, 0), (2, 118, 0)]⟩),
  (1151, ⟨17, 2, 784, [2, 5, 5, 23], [(0, 1, 0), (1, 296, 0)]⟩),
  (1153, ⟨5, 6, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3], [(0, 1, 0), (3, 20, 0), (7, 251, 0), (4, 96, 0), (3, 57, 0), (11, 166, 0)]⟩),
  (1163, ⟨5, 2, 650, [2, 7, 83], [(0, 1, 0), (1, 63, 0)]⟩),
  (1171, ⟨2, 6, 2, [2, 3, 3, 5, 13], [(0, 1, 0), (1, 1, 0), (11, 20, 0), (15, 45, 0), (2, 76, 0), (6, 216, 0)]⟩),
  (1181, ⟨7, 2, 388, [2, 2, 5, 59], [(0, 1, 0), (1, 104, 0)]⟩),
  (1187, ⟨2, 2, 1141, [2, 593], [(0, 1, 0), (1, 1, 0)]⟩),
  (1193, ⟨3, 2, 1043, [2, 2, 2, 149], [(0, 1, 0), (1, 270, 0)]⟩),
  (1201, ⟨11, 6, 11, [2, 2, 2, 2, 3, 5, 5], [(0, 1, 0), (1, 176, 0), (1, 321, 0), (1, 47, 0), (1, 214, 0), (5, 95, 0)]⟩),
  (1213, ⟨2, 6, 2, [2, 2, 3, 101], [(0, 1, 0), (1, 1, 0), (3, 10, 0), (6, 74, 0), (7, 288, 0), (5, 154, 0)]⟩),
  (1217, ⟨3, 2, 23, [2, 2, 2, 2, 2, 2, 19], [(0, 1, 0), (1, 60, 0)]⟩),
  (1223, ⟨5, 2, 855, [2, 13, 47], [(0, 1, 0), (1, 333, 0)]⟩),
  (1229, ⟨2, 2, 957, [2, 2, 307], [(0, 1, 0), (1, 1, 0)]⟩),
  (1231, ⟨3, 6, 3, [2, 3, 5, 41], [(0, 1, 0), (6, 209, 0), (1, 148, 0), (5, 345, 0), (1, 201, 0), (3, 268, 0)]⟩),
  (1237, ⟨2, 6, 2, [2, 2, 3, 103], [(0, 1, 0), (1, 1, 0), (8, 64, 0), (10, 319, 0), (3, 85, 0), (5, 171, 0)]⟩),
  (1249, ⟨7, 6, 7, [2, 2, 2, 2, 2, 3, 13], [(0, 1, 0), (9, 131, 0), (3, 368, 0), (5, 288, 0), (1, 46, 0), (1, 368, 0)]⟩),
  (1259, ⟨2, 2, 1153, [2, 17, 37], [(0, 1, 0), (1, 1, 0)]⟩),
  (1277, ⟨2, 2, 422, [2, 2, 11, 29], [(0, 1, 0), (1, 1, 0)]⟩),
  (1279, ⟨3, 6, 3, [2, 3, 3, 71], [(0, 1, 0), (26, 85, 0), (1, 229, 0), (8, 34, 0), (4, 10, 0), (3, 55, 0)]⟩),
  (1283, ⟨2, 2, 228, [2, 641], [(0, 1, 0), (1, 1, 0)]⟩),
  (1289, ⟨6, 2, 817, [2, 2, 2, 7, 23], [(0, 1, 0), (1, 379, 0)]⟩),
  (1291, ⟨2, 6, 2, [2, 3, 5, 43], [(0, 1, 0), (1, 1, 0), (6, 304, 0), (4, 55, 0), (2, 221, 0), (13, 77, 0)]⟩),
  (1297, ⟨10, 6, 10, [2, 2, 2, 2, 3, 3, 3, 3], [(0, 1, 0), (6, 335, 0), (2, 61, 0), (3, 116, 0), (2, 278, 0), (2, 158, 0)]⟩),
  (1301, ⟨2, 2, 603, [2, 2, 5, 5, 13], [(0, 1, 0), (1, 1, 0)]⟩),
]


set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem tableValid : table.all (fun r => valid r.1 r.2) = true := by
  decide +kernel

private def divisorsToTest : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def hasFactor (p : ℕ) : Bool :=
  divisorsToTest.any fun q => q < p && p % q == 0

private lemma prime_has_no_factor {p : ℕ} (hp : p.Prime) : hasFactor p = false := by
  cases h : hasFactor p with
  | false => rfl
  | true =>
    obtain ⟨q, hq, hboth⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hboth
    obtain ⟨hlt, hmod⟩ := hboth
    have hq2 : 1 < q := by
      have hc : divisorsToTest.all (fun x => 1 < x) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hc q hq)
    have hqd := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
    have he := (Nat.dvd_prime hp).mp hqd
    have hl := of_decide_eq_true hlt
    omega

private def testBatch (j : ℕ) : Bool :=
  let ps := table.map Prod.fst
  (List.range' (j * 100) 100).all fun p =>
    p ≤ 31 || 1302 < p || hasFactor p || ps.contains p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem batchOK (j : ℕ) (hj : j ≤ 13) : testBatch j = true := by
  interval_cases j <;> decide +kernel

theorem all_small (p : ℕ) (hp : p.Prime) (h₁ : 31 < p) (h₂ : p ≤ 1302)
    (a : ZMod p) : ∃ x y z : ZMod p, x ^ 6 + y ^ 6 + z ^ 6 = a := by
  have : Fact p.Prime := ⟨hp⟩
  let j := p / 100
  have hj : j ≤ 13 := by dsimp [j]; omega
  have hm : p ∈ List.range' (j * 100) 100 := by
    rw [List.mem_range'_1]
    dsimp [j]
    omega
  have hb := List.all_eq_true.mp (batchOK j hj) p hm
  simp only [decide_eq_false_iff_not.mpr (Nat.not_le.mpr h₁),
    decide_eq_false_iff_not.mpr (Nat.not_lt.mpr h₂), Bool.false_or,
    prime_has_no_factor hp] at hb
  obtain ⟨r, hr, hpr⟩ := List.mem_map.mp (List.contains_iff_mem.mp hb)
  obtain ⟨q, row⟩ := r
  change q = p at hpr
  subst q
  exact sound p row (List.all_eq_true.mp tableValid (p, row) hr) a

end A289740

theorem OMA.solution : type_of% @OMA.S_oeis_a289740.main := by
  refine ⟨⟨by decide, 15, A289740.missing31⟩, ?_⟩
  rintro p ⟨hp, a, haar⟩
  show p ≤ 31
  by_contra! h
  apply haar
  by_cases hn : p ≤ 1302
  · exact A289740.all_small p hp h hn a
  · have : Fact p.Prime := ⟨hp⟩
    exact A289740.all_large p (Nat.lt_of_not_ge hn) a
