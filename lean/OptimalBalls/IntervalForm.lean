-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Defs

/-! # The Dirichlet problem on an interval in the basis of sines -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace OptimalBalls

/-- The normalized sine functions of the interval `(a, a + l)`, extended by zero. -/
def sineFun (a l : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Ioo a (a + l)).indicator (fun t => Real.sqrt (2 / l) * Real.sin (Real.pi * (n + 1) * (t - a) / l)) t

private lemma integral_cos_mul_sub {a l : ℝ} (hl : 0 < l) (k : ℤ) :
    ∫ t in a..(a + l), Real.cos (Real.pi * (k : ℝ) * (t - a) / l) = if k = 0 then l else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [add_sub_cancel_left]
  · rw [show (if k = 0 then l else 0) = 0 by simp [hk]]
    set c : ℝ := Real.pi * (k : ℝ) / l
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hc : c ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hk') hl.ne'
    let F : ℝ → ℝ := fun t => Real.sin (c * (t - a)) / c
    have hderiv : ∀ t ∈ uIcc a (a + l),
        HasDerivAt F (Real.cos (Real.pi * (k : ℝ) * (t - a) / l)) t := by
      intro t _
      have h1 : HasDerivAt (fun t => c * (t - a)) (c * 1) t :=
        ((hasDerivAt_id t).sub_const a).const_mul c
      have h2 : HasDerivAt F (Real.cos (c * (t - a)) * (c * 1) / c) t := h1.sin.div_const c
      refine h2.congr_deriv ?_
      have harg : c * (t - a) = Real.pi * (k : ℝ) * (t - a) / l := by dsimp [c]; ring
      rw [harg, mul_one, mul_div_cancel_right₀ _ hc]
    have hcont : Continuous (fun t => Real.cos (Real.pi * (k : ℝ) * (t - a) / l)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have h1 : c * l = (k : ℝ) * Real.pi := by
      dsimp [c]
      rw [div_mul_cancel₀ _ hl.ne', mul_comm]
    simp only [F, add_sub_cancel_left, sub_self, mul_zero, Real.sin_zero, zero_div, sub_zero,
      h1, Real.sin_int_mul_pi]

theorem sineFun_orthonormal {a l : ℝ} (hl : 0 < l) (n m : ℕ) :
    ∫ t, sineFun a l n t * sineFun a l m t = if n = m then 1 else 0 := by
  set k₁ : ℤ := (n : ℤ) - (m : ℤ)
  set k₂ : ℤ := (n : ℤ) + (m : ℤ) + 2
  have h_eq : (fun t => sineFun a l n t * sineFun a l m t) =
      (Ioo a (a + l)).indicator (fun t => (1 / l) *
        (Real.cos (Real.pi * (k₁ : ℝ) * (t - a) / l) -
         Real.cos (Real.pi * (k₂ : ℝ) * (t - a) / l))) := by
    ext t
    by_cases ht : t ∈ Ioo a (a + l)
    · simp only [sineFun, indicator_of_mem ht]
      set x := Real.pi * ((n : ℝ) + 1) * (t - a) / l
      set y := Real.pi * ((m : ℝ) + 1) * (t - a) / l
      have hsub : Real.pi * (k₁ : ℝ) * (t - a) / l = x - y := by
        dsimp [k₁, x, y]; push_cast; ring
      have hadd : Real.pi * (k₂ : ℝ) * (t - a) / l = x + y := by
        dsimp [k₂, x, y]; push_cast; ring
      rw [hsub, hadd]
      have htrig : 2 * (Real.sin x * Real.sin y) = Real.cos (x - y) - Real.cos (x + y) := by
        linarith [Real.cos_sub x y, Real.cos_add x y]
      have hsq : Real.sqrt (2 / l) * Real.sqrt (2 / l) = 2 / l :=
        Real.mul_self_sqrt (by positivity)
      calc Real.sqrt (2 / l) * Real.sin x * (Real.sqrt (2 / l) * Real.sin y)
          = (Real.sqrt (2 / l) * Real.sqrt (2 / l)) * (Real.sin x * Real.sin y) := by ring
        _ = (1 / l) * (2 * (Real.sin x * Real.sin y)) := by rw [hsq]; ring
        _ = (1 / l) * (Real.cos (x - y) - Real.cos (x + y)) := by rw [htrig]
    · simp [sineFun, ht]
  have hc1 : Continuous (fun t => Real.cos (Real.pi * (k₁ : ℝ) * (t - a) / l)) := by fun_prop
  have hc2 : Continuous (fun t => Real.cos (Real.pi * (k₂ : ℝ) * (t - a) / l)) := by fun_prop
  rw [h_eq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ a + l),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      integral_cos_mul_sub hl k₁, integral_cos_mul_sub hl k₂]
  have hk₂ : k₂ ≠ 0 := by omega
  have hk₁ : k₁ = 0 ↔ n = m := by omega
  by_cases hnm : n = m
  · simp [hk₂, hk₁, hnm, inv_mul_cancel₀ hl.ne']
  · simp [hk₂, hk₁, hnm]

private def oddExt (a : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ := f (a + u) - f (a - u)

private lemma deriv_eq_zero_of_lt {a l : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ t, t ∉ Ioo a (a + l) → f t = 0) {t : ℝ} (ht : t < a) :
    deriv f t = 0 := by
  have heq : f =ᶠ[𝓝 t] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs =>
      hsupp s fun h => not_lt.mpr (le_of_lt hs) h.1
  exact ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq heq).deriv

private lemma oddExt_neg (a : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    oddExt a f (-u) = -oddExt a f u := by
  simp only [oddExt]
  rw [← sub_eq_add_neg, sub_neg_eq_add, neg_sub]

private lemma oddExt_continuous {a : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (oddExt a f) := by
  have hc : Continuous f := hf.continuous
  exact (hc.comp (continuous_const.add continuous_id)).sub
    (hc.comp (continuous_const.sub continuous_id))

private lemma oddExt_eq_of_mem_Ioo {a l : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ t, t ∉ Ioo a (a + l) → f t = 0) {u : ℝ} (hu : u ∈ Ioo 0 l) :
    oddExt a f u = f (a + u) := by
  have h0 : f (a - u) = 0 := hsupp (a - u) fun h => by linarith [hu.1, h.1]
  simp [oddExt, h0]

private lemma oddExt_at_l {a l : ℝ} (hl : 0 < l) {f : ℝ → ℂ}
    (hsupp : ∀ t, t ∉ Ioo a (a + l) → f t = 0) :
    oddExt a f l = 0 := by
  have h1 : f (a + l) = 0 := hsupp (a + l) fun h => lt_irrefl _ h.2
  have h2 : f (a - l) = 0 := hsupp (a - l) fun h => by linarith [h.1]
  simp [oddExt, h1, h2]

private lemma oddExt_at_neg_l {a l : ℝ} (hl : 0 < l) {f : ℝ → ℂ}
    (hsupp : ∀ t, t ∉ Ioo a (a + l) → f t = 0) :
    oddExt a f (-l) = 0 := by
  rw [oddExt_neg, oddExt_at_l hl hsupp, neg_zero]

private lemma hasDerivAt_oddExt {a : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (u : ℝ) :
    HasDerivAt (oddExt a f) (deriv f (a + u) + deriv f (a - u)) u := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have ha0 : HasDerivAt (fun x : ℝ => x - -a) 1 u := (hasDerivAt_id u).sub_const (-a)
  have ha : HasDerivAt (fun x : ℝ => a + x) 1 u :=
    ha0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
  have h1 : HasDerivAt (fun x : ℝ => f (a + x)) (deriv f (a + u)) u := by
    have h := (hdiff (a + u)).hasDerivAt.scomp u ha
    rw [one_smul ℝ] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hs0 : HasDerivAt (fun x : ℝ => (-1 : ℝ) * x - -a) ((-1 : ℝ) * 1) u :=
    ((hasDerivAt_id u).const_mul (-1 : ℝ)).sub_const (-a)
  rw [mul_one] at hs0
  have hs : HasDerivAt (fun x : ℝ => a - x) (-1) u :=
    hs0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by ring)
  have h2 : HasDerivAt (fun x : ℝ => f (a - x)) (-deriv f (a - u)) u := by
    have h := (hdiff (a - u)).hasDerivAt.scomp u hs
    rw [neg_one_smul ℝ] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have h12 := h1.sub h2
  rw [sub_neg_eq_add] at h12
  exact h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [oddExt])

private lemma deriv_oddExt {a : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (u : ℝ) :
    deriv (oddExt a f) u = deriv f (a + u) + deriv f (a - u) :=
  (hasDerivAt_oddExt hf u).deriv

private lemma deriv_oddExt_continuous {a : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv (oddExt a f)) := by
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hfun : deriv (oddExt a f) = fun u => deriv f (a + u) + deriv f (a - u) :=
    funext (deriv_oddExt hf)
  rw [hfun]
  exact (hc.comp (continuous_const.add continuous_id)).add
    (hc.comp (continuous_const.sub continuous_id))

private lemma deriv_oddExt_neg {a : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (u : ℝ) :
    deriv (oddExt a f) (-u) = deriv (oddExt a f) u := by
  rw [deriv_oddExt hf, deriv_oddExt hf, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

private lemma deriv_oddExt_eq_of_mem_Ioo {a l : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ t, t ∉ Ioo a (a + l) → f t = 0) {u : ℝ} (hu : u ∈ Ioo 0 l) :
    deriv (oddExt a f) u = deriv f (a + u) := by
  rw [deriv_oddExt hf, deriv_eq_zero_of_lt hsupp (t := a - u) (by linarith [hu.1]), add_zero]

private lemma integral_even_symm {a l : ℝ} (hl : 0 < l) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (heven : ∀ u, φ (-u) = φ u)
    (heq : ∀ u ∈ Ioo 0 l, φ u = ψ (a + u)) :
    ∫ u in (-l)..l, φ u = 2 * ∫ t in Ioo a (a + l), ψ t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hφ.intervalIntegrable (-l) 0) (hφ.intervalIntegrable 0 l)]
  have hleft : ∫ u in (-l)..0, φ u = ∫ u in (0 : ℝ)..l, φ u := by
    have h1 : ∫ u in (0 : ℝ)..l, φ (-u) = ∫ u in (-l)..0, φ u := by
      simpa using intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := l) φ
    rw [← h1]
    exact intervalIntegral.integral_congr fun u _ => heven u
  have hright : ∫ u in (0 : ℝ)..l, φ u = ∫ t in Ioo a (a + l), ψ t := by
    rw [intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo heq,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl.le,
        intervalIntegral.integral_comp_add_left ψ a, add_zero,
        intervalIntegral.integral_of_le (by linarith : a ≤ a + l),
        integral_Ioc_eq_integral_Ioo]
  rw [hleft, hright]
  ring

private def fCoeff (l : ℝ) (h : ℝ → ℂ) (k : ℤ) : ℂ :=
  (2 * l)⁻¹ • ∫ u in (-l)..l,
    Complex.exp (-((Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) / (l : ℂ))) * h u

private lemma fCoeff_deriv {a l : ℝ} (hl : 0 < l) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ t, t ∉ Ioo a (a + l) → f t = 0) (k : ℤ) :
    fCoeff l (deriv (oddExt a f)) k =
      ((Real.pi : ℂ) * Complex.I * (k : ℂ) / (l : ℂ)) * fCoeff l (oddExt a f) k := by
  set c : ℂ := -((Real.pi : ℂ) * Complex.I * (k : ℂ) / (l : ℂ))
  have harg : ∀ u : ℝ,
      -((Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) / (l : ℂ)) = c * (u : ℂ) := by
    intro u; dsimp [c]; ring
  have hderiv : ∀ u ∈ uIcc (-l) l,
      HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) * oddExt a f u)
        (c * Complex.exp (c * (u : ℂ)) * oddExt a f u +
          Complex.exp (c * (u : ℂ)) * deriv (oddExt a f) u) u := by
    intro u _
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        (c * Complex.exp (c * (u : ℂ))) u := by
      have h1 : HasDerivAt (fun z : ℂ => c * z) c (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).const_mul c
      have h2 : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
          (Complex.exp (c * (u : ℂ)) * c) (u : ℂ) :=
        (Complex.hasDerivAt_exp (c * (u : ℂ))).comp (u : ℂ) h1
      simpa [mul_comm] using h2.comp_ofReal
    have hg : HasDerivAt (oddExt a f) (deriv (oddExt a f) u) u := by
      rw [deriv_oddExt hf u]
      exact hasDerivAt_oddExt hf u
    exact hexp.mul hg
  have hcexp : Continuous (fun u : ℝ => Complex.exp (c * (u : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcont1 : Continuous (fun u : ℝ => c * Complex.exp (c * (u : ℂ)) * oddExt a f u) :=
    (continuous_const.mul hcexp).mul (oddExt_continuous hf)
  have hcont2 : Continuous (fun u : ℝ => Complex.exp (c * (u : ℂ)) * deriv (oddExt a f) u) :=
    hcexp.mul (deriv_oddExt_continuous hf)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.add hcont2).intervalIntegrable _ _)
  rw [oddExt_at_l hl hsupp, oddExt_at_neg_l hl hsupp, mul_zero, mul_zero, sub_self] at hftc
  rw [intervalIntegral.integral_add
        (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)] at hftc
  have hmul : ∫ u in (-l)..l, c * Complex.exp (c * (u : ℂ)) * oddExt a f u =
      c * ∫ u in (-l)..l, Complex.exp (c * (u : ℂ)) * oddExt a f u := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul c _
  rw [hmul] at hftc
  have hint : ∫ u in (-l)..l, Complex.exp (c * (u : ℂ)) * deriv (oddExt a f) u =
      (-c) * ∫ u in (-l)..l, Complex.exp (c * (u : ℂ)) * oddExt a f u := by
    linear_combination hftc
  unfold fCoeff
  simp_rw [harg]
  rw [hint, Complex.real_smul, Complex.real_smul]
  have hnegc : -c = (Real.pi : ℂ) * Complex.I * (k : ℂ) / (l : ℂ) := by dsimp [c]; ring
  rw [hnegc]
  ring

private lemma fCoeff_zero {a l : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    fCoeff l (oddExt a f) 0 = 0 := by
  unfold fCoeff
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, neg_zero, Complex.exp_zero, one_mul]
  have hc : Continuous (oddExt a f) := oddExt_continuous hf
  rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-l) 0) (hc.intervalIntegrable 0 l)]
  have hleft : ∫ u in (-l)..0, oddExt a f u = -(∫ u in (0 : ℝ)..l, oddExt a f u) := by
    have h1 : ∫ u in (0 : ℝ)..l, oddExt a f (-u) = ∫ u in (-l)..0, oddExt a f u := by
      simpa using intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := l) (oddExt a f)
    rw [← h1]
    simp_rw [oddExt_neg]
    exact intervalIntegral.integral_neg
  rw [hleft, neg_add_cancel, smul_zero]

private lemma fCoeff_neg {a l : ℝ} {f : ℝ → ℂ} (k : ℤ) :
    fCoeff l (oddExt a f) (-k) = -fCoeff l (oddExt a f) k := by
  unfold fCoeff
  rw [← smul_neg]
  congr 1
  have h1 := intervalIntegral.integral_comp_neg (a := -l) (b := l)
    (fun u =>
      Complex.exp (-((Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) / (l : ℂ))) * oddExt a f u)
  simp only [neg_neg] at h1
  rw [← h1, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have harg : -((Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (u : ℂ) / (l : ℂ)) =
      -((Real.pi : ℂ) * Complex.I * (k : ℂ) * ((-u : ℝ) : ℂ) / (l : ℂ)) := by
    push_cast; ring
  rw [oddExt_neg, harg, mul_neg, neg_neg]

private lemma norm_sq_fCoeff_succ {a l : ℝ} (hl : 0 < l) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ t, t ∉ Ioo a (a + l) → f t = 0) (n : ℕ) :
    ‖fCoeff l (oddExt a f) ((n + 1 : ℕ) : ℤ)‖ ^ 2 =
      (1 / (2 * l)) * ‖∫ t, (sineFun a l n t : ℂ) * f t‖ ^ 2 := by
  set k : ℤ := ((n + 1 : ℕ) : ℤ)
  set φ : ℝ → ℂ := fun u =>
    Complex.exp (-((Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) / (l : ℂ))) * oddExt a f u
  have hφ : Continuous φ :=
    (Complex.continuous_exp.comp
      (((continuous_const.mul Complex.continuous_ofReal).div_const (l : ℂ)).neg)).mul
      (oddExt_continuous hf)
  have hsplit : ∫ u in (-l)..l, φ u =
      (-2 * Complex.I) * ∫ u in (0 : ℝ)..l,
        (Real.sin (Real.pi * ((n : ℝ) + 1) * u / l) : ℂ) * oddExt a f u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hφ.intervalIntegrable (-l) 0) (hφ.intervalIntegrable 0 l)]
    have hleft : ∫ u in (-l)..0, φ u =
        ∫ u in (0 : ℝ)..l,
          -(Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) / (l : ℂ)) *
            oddExt a f u) := by
      have h1 : ∫ u in (0 : ℝ)..l, φ (-u) = ∫ u in (-l)..0, φ u := by
        simpa using intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := l) φ
      rw [← h1]
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp [φ]
      have harg : -((Real.pi : ℂ) * Complex.I * (k : ℂ) * ((-u : ℝ) : ℂ) / (l : ℂ)) =
          (Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) / (l : ℂ) := by
        push_cast; ring
      rw [harg, oddExt_neg, mul_neg]
    have hcont_left : Continuous (fun u : ℝ =>
        -(Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) / (l : ℂ)) *
          oddExt a f u)) :=
      ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).div_const (l : ℂ))).mul
        (oddExt_continuous hf)).neg
    rw [hleft, ← intervalIntegral.integral_add
          (hcont_left.intervalIntegrable 0 l) (hφ.intervalIntegrable 0 l),
        ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [φ]
    set r : ℝ := Real.pi * ((n : ℝ) + 1) * u / l
    have ha1 : (Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) / (l : ℂ) = (r : ℂ) * Complex.I := by
      dsimp [k, r]; push_cast; ring
    have ha2 : -((Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ) / (l : ℂ)) =
        (-(r : ℂ)) * Complex.I := by
      rw [ha1]; ring
    rw [ha2, ha1, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_sin]
    ring
  set I : ℂ := ∫ t in Ioo a (a + l),
    (Real.sin (Real.pi * ((n : ℝ) + 1) * (t - a) / l) : ℂ) * f t
  have hI1 : ∫ u in (0 : ℝ)..l,
      (Real.sin (Real.pi * ((n : ℝ) + 1) * u / l) : ℂ) * oddExt a f u = I := by
    have hcongr : ∀ u ∈ Ioo 0 l,
        (Real.sin (Real.pi * ((n : ℝ) + 1) * u / l) : ℂ) * oddExt a f u =
        (Real.sin (Real.pi * ((n : ℝ) + 1) * ((a + u) - a) / l) : ℂ) * f (a + u) := by
      intro u hu
      rw [oddExt_eq_of_mem_Ioo hsupp hu, add_sub_cancel_left]
    rw [intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hcongr,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl.le,
        intervalIntegral.integral_comp_add_left
          (fun t => (Real.sin (Real.pi * ((n : ℝ) + 1) * (t - a) / l) : ℂ) * f t) a,
        add_zero, intervalIntegral.integral_of_le (by linarith : a ≤ a + l),
        integral_Ioc_eq_integral_Ioo]
  have hI2 : ∫ t, (sineFun a l n t : ℂ) * f t = (Real.sqrt (2 / l) : ℂ) * I := by
    have h_ind : (fun t => (sineFun a l n t : ℂ) * f t) =
        (Ioo a (a + l)).indicator (fun t => (Real.sqrt (2 / l) : ℂ) *
          ((Real.sin (Real.pi * ((n : ℝ) + 1) * (t - a) / l) : ℂ) * f t)) := by
      ext t
      by_cases ht : t ∈ Ioo a (a + l)
      · simp only [sineFun, indicator_of_mem ht, Complex.ofReal_mul]
        ring
      · simp [sineFun, ht]
    rw [h_ind, integral_indicator measurableSet_Ioo, integral_const_mul]
  have hfcoeff : fCoeff l (oddExt a f) k = (2 * l)⁻¹ • ((-2 * Complex.I) * I) := by
    unfold fCoeff
    change (2 * l)⁻¹ • ∫ u in (-l)..l, φ u = _
    rw [hsplit, hI1]
  have h2I : ‖(-2 * Complex.I : ℂ)‖ = 2 := by simp
  have hnorm1 : ‖fCoeff l (oddExt a f) k‖ = l⁻¹ * ‖I‖ := by
    rw [hfcoeff, norm_smul, norm_mul, h2I, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (2 * l)⁻¹)]
    field_simp [hl.ne']
  have hnorm2 : ‖∫ t, (sineFun a l n t : ℂ) * f t‖ = Real.sqrt (2 / l) * ‖I‖ := by
    rw [hI2, norm_mul]
    have hsr : ‖(Real.sqrt (2 / l) : ℂ)‖ = Real.sqrt (2 / l) := by
      simp [abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hsr]
  rw [hnorm1, hnorm2, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / l)]
  field_simp [hl.ne']

private lemma hasSum_sq_fCoeff {l : ℝ} (hl : 0 < l) {h : ℝ → ℂ} (hc : Continuous h) :
    HasSum (fun k : ℤ => ‖fCoeff l h k‖ ^ 2) ((2 * l)⁻¹ * ∫ u in (-l)..l, ‖h u‖ ^ 2) := by
  have hab : -l < l := by linarith
  have h2l : l - -l = 2 * l := by ring
  haveI : IsFiniteMeasure (volume.restrict (Ioc (-l) l)) := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have hne : (Icc (-l) l).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne hc.norm.continuousOn
  have hL2 : MemLp h 2 (volume.restrict (Ioc (-l) l)) :=
    MemLp.of_bound hc.aestronglyMeasurable ‖h x₀‖
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
        isMaxOn_iff.mp hx₀ u (Ioc_subset_Icc_self hu))
  have hcoeff : ∀ k : ℤ, fourierCoeffOn hab h k = fCoeff l h k := by
    intro k
    rw [fourierCoeffOn_eq_integral h k hab]
    unfold fCoeff
    have hinv : (1 / (l - -l) : ℝ) = (2 * l)⁻¹ := by rw [h2l, one_div]
    rw [hinv]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [smul_eq_mul, fourier_coe_apply]
    congr 1
    congr 1
    have h2lc : ((l - -l : ℝ) : ℂ) = 2 * (l : ℂ) := by rw [h2l]; push_cast; ring
    rw [h2lc, Int.cast_neg]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * -(k : ℂ) * (u : ℂ) / (2 * (l : ℂ)) =
        2 * -((Real.pi : ℂ) * Complex.I * (k : ℂ) * (u : ℂ)) / (2 * (l : ℂ)) by ring]
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0), neg_div]
  have hparseval := hasSum_sq_fourierCoeffOn hab hL2
  simp_rw [hcoeff] at hparseval
  rw [smul_eq_mul, h2l] at hparseval
  exact hparseval

/-- `∫|f'|² ≥ ∫|f|² - ∑_n (1 - π²(n+1)²/l²)_+ |⟨s_n, f⟩|²` for functions that vanish outside of the interval. -/
theorem interval_form_bound {a l : ℝ} (hl : 0 < l) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ t, t ∉ Ioo a (a + l) → f t = 0) {N : ℕ} (hN : l ≤ Real.pi * (N + 1)) :
    (∫ t in Ioo a (a + l), ‖f t‖ ^ 2)
      - ∑ n ∈ Finset.range N, max (1 - (Real.pi * (n + 1) / l) ^ 2) 0 * ‖∫ t, (sineFun a l n t : ℂ) * f t‖ ^ 2
    ≤ ∫ t in Ioo a (a + l), ‖deriv f t‖ ^ 2 := by
  have hsum0 : HasSum (fun k : ℤ => ‖fCoeff l (oddExt a f) k‖ ^ 2)
      (l⁻¹ * ∫ t in Ioo a (a + l), ‖f t‖ ^ 2) := by
    have h := hasSum_sq_fCoeff hl (oddExt_continuous (a := a) hf)
    have hint : ∫ u in (-l)..l, ‖oddExt a f u‖ ^ 2 = 2 * ∫ t in Ioo a (a + l), ‖f t‖ ^ 2 :=
      integral_even_symm hl ((oddExt_continuous hf).norm.pow 2)
        (fun u => by rw [oddExt_neg, norm_neg])
        (fun u hu => by rw [oddExt_eq_of_mem_Ioo hsupp hu])
    rw [hint] at h
    convert h using 1
    field_simp [hl.ne']
  have hsum1 : HasSum (fun k : ℤ => (Real.pi * (k : ℝ) / l) ^ 2 * ‖fCoeff l (oddExt a f) k‖ ^ 2)
      (l⁻¹ * ∫ t in Ioo a (a + l), ‖deriv f t‖ ^ 2) := by
    have h := hasSum_sq_fCoeff hl (deriv_oddExt_continuous (a := a) hf)
    have hint : ∫ u in (-l)..l, ‖deriv (oddExt a f) u‖ ^ 2 =
        2 * ∫ t in Ioo a (a + l), ‖deriv f t‖ ^ 2 :=
      integral_even_symm hl ((deriv_oddExt_continuous (a := a) hf).norm.pow 2)
        (fun u => by rw [deriv_oddExt_neg hf])
        (fun u hu => by rw [deriv_oddExt_eq_of_mem_Ioo hf hsupp hu])
    have hterm : (fun k : ℤ => ‖fCoeff l (deriv (oddExt a f)) k‖ ^ 2) =
        (fun k : ℤ => (Real.pi * (k : ℝ) / l) ^ 2 * ‖fCoeff l (oddExt a f) k‖ ^ 2) := by
      ext k
      rw [fCoeff_deriv hl hf hsupp k, norm_mul, mul_pow]
      congr 1
      have hnorm : ‖(Real.pi : ℂ) * Complex.I * (k : ℂ) / (l : ℂ)‖ = |Real.pi * (k : ℝ) / l| := by
        have heq : (Real.pi : ℂ) * Complex.I * (k : ℂ) / (l : ℂ) =
            ((Real.pi * (k : ℝ) / l : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, sq_abs]
    rw [hterm, hint] at h
    convert h using 1
    field_simp [hl.ne']
  let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0
  let w : ℤ → ℝ := fun k =>
    if k ∈ S then max (1 - (Real.pi * (k : ℝ) / l) ^ 2) 0 * ‖fCoeff l (oddExt a f) k‖ ^ 2 else 0
  have hsum_w : HasSum w (∑ k ∈ S, w k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by simp [w, hk]
  have hpt : ∀ k : ℤ,
      ‖fCoeff l (oddExt a f) k‖ ^ 2 - w k ≤
        (Real.pi * (k : ℝ) / l) ^ 2 * ‖fCoeff l (oddExt a f) k‖ ^ 2 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : fCoeff l (oddExt a f) 0 = 0 := fCoeff_zero hf
      have hmem : (0 : ℤ) ∉ S := by simp [S]
      simp [w, hmem, h0]
    · by_cases hkS : k ∈ S
      · have hw : w k = max (1 - (Real.pi * (k : ℝ) / l) ^ 2) 0 * ‖fCoeff l (oddExt a f) k‖ ^ 2 := by
          simp [w, hkS]
        rw [hw]
        have hmax : 1 - (Real.pi * (k : ℝ) / l) ^ 2 ≤ max (1 - (Real.pi * (k : ℝ) / l) ^ 2) 0 :=
          le_max_left _ _
        have hsq : 0 ≤ ‖fCoeff l (oddExt a f) k‖ ^ 2 := sq_nonneg _
        nlinarith
      · have hw : w k = 0 := by simp [w, hkS]
        rw [hw, sub_zero]
        have hge : (N : ℝ) + 1 ≤ |(k : ℝ)| := by
          have hnot : ¬ (-(N : ℤ) ≤ k ∧ k ≤ (N : ℤ)) := by
            intro h
            exact hkS (Finset.mem_erase.mpr ⟨hk0, Finset.mem_Icc.mpr h⟩)
          have habs_int : (N : ℤ) + 1 ≤ |k| := by
            by_cases hk : 0 ≤ k
            · rw [abs_of_nonneg hk]; omega
            · rw [abs_of_neg (by omega : k < 0)]; omega
          have habs : (((N : ℤ) + 1 : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := Int.cast_le.mpr habs_int
          simpa [Int.cast_abs] using habs
        have hpi : l ≤ Real.pi * |(k : ℝ)| := by
          have : Real.pi * ((N : ℝ) + 1) ≤ Real.pi * |(k : ℝ)| :=
            mul_le_mul_of_nonneg_left hge Real.pi_pos.le
          linarith
        have hratio : 1 ≤ Real.pi * |(k : ℝ)| / l := (one_le_div hl).mpr hpi
        have hsq1 : 1 ≤ (Real.pi * (k : ℝ) / l) ^ 2 := by
          have h2 : (Real.pi * |(k : ℝ)| / l) ^ 2 = (Real.pi * (k : ℝ) / l) ^ 2 := by
            rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
          nlinarith
        nlinarith [sq_nonneg ‖fCoeff l (oddExt a f) k‖]
  have hsum_S : ∑ k ∈ S, w k =
      l⁻¹ * ∑ n ∈ Finset.range N,
        max (1 - (Real.pi * ((n : ℝ) + 1) / l) ^ 2) 0 *
          ‖∫ t, (sineFun a l n t : ℂ) * f t‖ ^ 2 := by
    let ePos : ℕ ↪ ℤ := ⟨fun n => ((n + 1 : ℕ) : ℤ), fun _ _ h => by dsimp only at h; omega⟩
    let eNeg : ℕ ↪ ℤ := ⟨fun n => -((n + 1 : ℕ) : ℤ), fun _ _ h => by dsimp only at h; omega⟩
    have hePos : ∀ n : ℕ, ePos n = ((n + 1 : ℕ) : ℤ) := fun _ => rfl
    have heNeg : ∀ n : ℕ, eNeg n = -((n + 1 : ℕ) : ℤ) := fun _ => rfl
    let Spos : Finset ℤ := (Finset.range N).map ePos
    let Sneg : Finset ℤ := (Finset.range N).map eNeg
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Spos, Sneg, Finset.mem_map, Finset.mem_range, hePos, heNeg] at h1 h2
      obtain ⟨n1, _, rfl⟩ := h1
      obtain ⟨n2, _, h2'⟩ := h2
      omega
    have hU : S = Spos ∪ Sneg := by
      ext k
      simp only [S, Spos, Sneg, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
        Finset.mem_map, Finset.mem_range, hePos, heNeg]
      constructor
      · rintro ⟨hk0, hlo, hhi⟩
        by_cases hpos : 0 < k
        · left
          exact ⟨(k - 1).toNat, by omega, by omega⟩
        · right
          exact ⟨(-k - 1).toNat, by omega, by omega⟩
      · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
    rw [hU, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib,
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : n < N := Finset.mem_range.mp hn
    have hmemP : ePos n ∈ S := by
      simp only [S, hePos, Finset.mem_erase, Finset.mem_Icc]
      omega
    have hmemN : eNeg n ∈ S := by
      simp only [S, heNeg, Finset.mem_erase, Finset.mem_Icc]
      omega
    have hsqP : (Real.pi * ((ePos n : ℤ) : ℝ) / l) ^ 2 = (Real.pi * ((n : ℝ) + 1) / l) ^ 2 := by
      rw [hePos]; push_cast; ring
    have hwP : w (ePos n) =
        max (1 - (Real.pi * ((n : ℝ) + 1) / l) ^ 2) 0 *
          ‖fCoeff l (oddExt a f) ((n + 1 : ℕ) : ℤ)‖ ^ 2 := by
      have h1 : w (ePos n) =
          max (1 - (Real.pi * ((ePos n : ℤ) : ℝ) / l) ^ 2) 0 *
            ‖fCoeff l (oddExt a f) (ePos n)‖ ^ 2 := by simp [w, hmemP]
      rw [h1, hsqP, hePos]
    have hsqN : (Real.pi * ((eNeg n : ℤ) : ℝ) / l) ^ 2 = (Real.pi * ((n : ℝ) + 1) / l) ^ 2 := by
      rw [heNeg]; push_cast; ring
    have hwN : w (eNeg n) =
        max (1 - (Real.pi * ((n : ℝ) + 1) / l) ^ 2) 0 *
          ‖fCoeff l (oddExt a f) ((n + 1 : ℕ) : ℤ)‖ ^ 2 := by
      have h1 : w (eNeg n) =
          max (1 - (Real.pi * ((eNeg n : ℤ) : ℝ) / l) ^ 2) 0 *
            ‖fCoeff l (oddExt a f) (eNeg n)‖ ^ 2 := by simp [w, hmemN]
      rw [h1, hsqN, heNeg, fCoeff_neg, norm_neg]
    rw [hwP, hwN, norm_sq_fCoeff_succ hl hf hsupp n]
    field_simp [hl.ne']
    ring
  have hle : l⁻¹ * (∫ t in Ioo a (a + l), ‖f t‖ ^ 2) - ∑ k ∈ S, w k ≤
      l⁻¹ * ∫ t in Ioo a (a + l), ‖deriv f t‖ ^ 2 :=
    hasSum_le hpt (hsum0.sub hsum_w) hsum1
  rw [hsum_S] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hl.le
  have hl1 : l * (l⁻¹ * (∫ t in Ioo a (a + l), ‖f t‖ ^ 2) -
      l⁻¹ * ∑ n ∈ Finset.range N,
        max (1 - (Real.pi * ((n : ℝ) + 1) / l) ^ 2) 0 *
          ‖∫ t, (sineFun a l n t : ℂ) * f t‖ ^ 2) =
      (∫ t in Ioo a (a + l), ‖f t‖ ^ 2) -
      ∑ n ∈ Finset.range N,
        max (1 - (Real.pi * ((n : ℝ) + 1) / l) ^ 2) 0 *
          ‖∫ t, (sineFun a l n t : ℂ) * f t‖ ^ 2 := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul, one_mul]
  have hl2 : l * (l⁻¹ * ∫ t in Ioo a (a + l), ‖deriv f t‖ ^ 2) =
      ∫ t in Ioo a (a + l), ‖deriv f t‖ ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
  linarith

end OptimalBalls

end
