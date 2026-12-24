-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Defs

/-! # The one-dimensional problem: the Riemann sum `f(l)` -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace OptimalBalls

/-- `f(l) = (l/π) ∫_0^1 (1-u²)^β du - ∑_{n ≥ 1} (1 - π²n²/l²)_+^β`, the deficit of an interval of length `l`. -/
def intervalDeficit (β l : ℝ) : ℝ :=
  l / Real.pi * (∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ β)
    - ∑' n : ℕ, (max (1 - (Real.pi * (n + 1) / l) ^ 2) 0) ^ β

/-! ### The profile `g(t) = (1 - t²)_+^β` and its primitive -/

private def gP (β t : ℝ) : ℝ := (max (1 - t ^ 2) 0) ^ β

private def GP (β x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, gP β t

private def dP (β t : ℝ) : ℝ := β * (max (1 - t ^ 2) 0) ^ (β - 1) * (-(2 * t))

private lemma base_cont : Continuous fun t : ℝ => max (1 - t ^ 2) 0 :=
  (continuous_const.sub (continuous_pow 2)).max continuous_const

private lemma gP_cont {β : ℝ} (hβ : 0 ≤ β) : Continuous (gP β) :=
  base_cont.rpow_const fun _ => Or.inr hβ

private lemma gP_zero {β t : ℝ} (hβ : 0 < β) (ht : 1 ≤ t) : gP β t = 0 := by
  have h : max (1 - t ^ 2) 0 = 0 := max_eq_right (by nlinarith)
  unfold gP
  rw [h, Real.zero_rpow hβ.ne']

private lemma gP_at_zero (β : ℝ) : gP β 0 = 1 := by
  have h : max (1 - (0 : ℝ) ^ 2) 0 = 1 := by
    rw [max_eq_left (by norm_num)]
    norm_num
  unfold gP
  rw [h, Real.one_rpow]

private lemma gP_anti {β s t : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hst : s ≤ t) : gP β t ≤ gP β s := by
  have h : 1 - t ^ 2 ≤ 1 - s ^ 2 := by nlinarith
  unfold gP
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max h le_rfl) hβ

private lemma GP_one (β : ℝ) : ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ β = GP β 1 := by
  unfold GP
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le zero_le_one] at hu
  have h0 : 0 ≤ u := hu.1
  have h1 : u ≤ 1 := hu.2
  have h : max (1 - u ^ 2) 0 = 1 - u ^ 2 := max_eq_left (by nlinarith)
  change (1 - u ^ 2) ^ β = (max (1 - u ^ 2) 0) ^ β
  rw [h]

private lemma GP_deriv {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : HasDerivAt (GP β) (gP β x) x :=
  ((gP_cont hβ).integral_hasStrictDerivAt 0 x).hasDerivAt

private lemma GP_add {β : ℝ} (hβ : 0 ≤ β) (a b : ℝ) :
    GP β a + ∫ t in a..b, gP β t = GP β b := by
  unfold GP
  exact intervalIntegral.integral_add_adjacent_intervals
    ((gP_cont hβ).intervalIntegrable 0 a) ((gP_cont hβ).intervalIntegrable a b)

private lemma GP_ge {β x : ℝ} (hβ : 0 < β) (hx : 1 ≤ x) : GP β x = GP β 1 := by
  have h2 : ∫ t in (1 : ℝ)..x, gP β t = ∫ t in (1 : ℝ)..x, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hx] at hu
    exact gP_zero hβ hu.1
  rw [← GP_add hβ.le 1 x, h2, intervalIntegral.integral_zero, add_zero]

private lemma GP_step {β a b : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * gP β b ≤ GP β b - GP β a := by
  have h1 : ∫ t in a..b, gP β b ≤ ∫ t in a..b, gP β t :=
    intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
      ((gP_cont hβ).intervalIntegrable _ _) fun x hx => gP_anti hβ (ha.trans hx.1) hx.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 := GP_add hβ a b
  linarith

/-! ### The deficit as a finite sum -/

private lemma deficit_eq {β l h : ℝ} (hβ : 0 < β) (hl : 0 < l) (hh : h = Real.pi / l) (N : ℕ)
    (hN : 1 ≤ h * N) :
    intervalDeficit β l
      = l / Real.pi * GP β (h * N) - ∑ n ∈ Finset.range N, gP β (h * ((n : ℝ) + 1)) := by
  have h0 : 0 < h := by rw [hh]; exact div_pos Real.pi_pos hl
  have hs : ∑' n : ℕ, (max (1 - (Real.pi * ((n : ℝ) + 1) / l) ^ 2) 0) ^ β
      = ∑ n ∈ Finset.range N, gP β (h * ((n : ℝ) + 1)) := by
    have e : ∀ n : ℕ, (max (1 - (Real.pi * ((n : ℝ) + 1) / l) ^ 2) 0) ^ β
        = gP β (h * ((n : ℝ) + 1)) := by
      intro n
      have e1 : Real.pi * ((n : ℝ) + 1) / l = h * ((n : ℝ) + 1) := by rw [hh]; ring
      rw [e1]
      rfl
    rw [tsum_congr e]
    refine tsum_eq_sum fun n hn => gP_zero hβ ?_
    have h1 : N ≤ n := by simpa using hn
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast h1
    have h3 : h * (N : ℝ) ≤ h * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) h0.le
    linarith
  unfold intervalDeficit
  rw [GP_one, hs, GP_ge hβ hN]

private lemma lower_sum {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (N : ℕ) :
    h * ∑ n ∈ Finset.range N, gP β (h * ((n : ℝ) + 1)) ≤ GP β (h * N) := by
  induction N with
  | zero => simp [GP]
  | succ n ih =>
    have h1 : 0 ≤ h * (n : ℝ) := mul_nonneg hh (Nat.cast_nonneg n)
    have h2 := GP_step (a := h * (n : ℝ)) (b := h * ((n : ℝ) + 1)) hβ h1 (by linarith)
    have e : h * ((n : ℝ) + 1) - h * (n : ℝ) = h := by ring
    rw [e] at h2
    rw [Finset.sum_range_succ, mul_add, Nat.cast_add, Nat.cast_one]
    linarith

theorem intervalDeficit_nonneg {β l : ℝ} (hβ : 1 ≤ β) (hl : 0 < l) : 0 ≤ intervalDeficit β l := by
  have hb : 0 < β := by linarith
  have hp : 0 < Real.pi := Real.pi_pos
  obtain ⟨h, hh⟩ : ∃ h, h = Real.pi / l := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; exact div_pos hp hl
  have lp : l / Real.pi * h = 1 := by rw [hh]; field_simp
  have hN : 1 ≤ h * (⌈l / Real.pi⌉₊ : ℝ) := by
    have h1 : h * (l / Real.pi) ≤ h * (⌈l / Real.pi⌉₊ : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) h0.le
    linarith
  rw [deficit_eq hb hl hh _ hN]
  have k := mul_le_mul_of_nonneg_left (lower_sum hb.le h0.le ⌈l / Real.pi⌉₊) (div_pos hl hp).le
  rw [← mul_assoc, lp, one_mul] at k
  linarith

/-! ### The trapezoidal rule for a `C¹` profile -/

private lemma pos_rpow_deriv {β : ℝ} (hβ : 1 < β) (s : ℝ) :
    HasDerivAt (fun x : ℝ => (max x 0) ^ β) (β * (max s 0) ^ (β - 1)) s := by
  have hb : β ≠ 0 := ne_of_gt (by linarith)
  have hb1 : β - 1 ≠ 0 := ne_of_gt (by linarith)
  have hne : ∀ y : ℝ, y ≠ 0 →
      HasDerivAt (fun x : ℝ => (max x 0) ^ β) (β * (max y 0) ^ (β - 1)) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have h1 : (fun x : ℝ => (max x 0) ^ β) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with z hz
        have hz' : z ≤ 0 := le_of_lt hz
        change (max z 0) ^ β = 0
        rw [max_eq_right hz', Real.zero_rpow hb]
      have h2 : β * (max y 0) ^ (β - 1) = 0 := by
        rw [max_eq_right h.le, Real.zero_rpow hb1, mul_zero]
      rw [h2]
      exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h1
    · have h1 : (fun x : ℝ => (max x 0) ^ β) =ᶠ[𝓝 y] fun x => x ^ β := by
        filter_upwards [Ioi_mem_nhds h] with z hz
        have hz' : 0 ≤ z := le_of_lt hz
        change (max z 0) ^ β = z ^ β
        rw [max_eq_left hz']
      have h2 : β * (max y 0) ^ (β - 1) = β * y ^ (β - 1) := by
        rw [max_eq_left (le_of_lt h)]
      rw [h2]
      exact (Real.hasDerivAt_rpow_const (Or.inl hy)).congr_of_eventuallyEq h1
  by_cases hs : s = 0
  · subst hs
    have c0 : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
    have c1 : Continuous fun x : ℝ => (max x 0) ^ β :=
      c0.rpow_const fun _ => Or.inr (by linarith)
    have c2 : Continuous fun x : ℝ => β * (max x 0) ^ (β - 1) :=
      continuous_const.mul (c0.rpow_const fun _ => Or.inr (by linarith))
    exact hasDerivAt_of_hasDerivAt_of_ne (f := fun x : ℝ => (max x 0) ^ β)
      (g := fun x : ℝ => β * (max x 0) ^ (β - 1)) hne c1.continuousAt c2.continuousAt
  · exact hne s hs

private lemma gP_deriv {β : ℝ} (hβ : 1 < β) (t : ℝ) : HasDerivAt (gP β) (dP β t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
    have h := (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
    have e : -(((2 : ℕ) : ℝ) * t ^ (2 - 1)) = -(2 * t) := by norm_num
    rw [e] at h
    exact h
  exact HasDerivAt.comp (h := fun t : ℝ => 1 - t ^ 2) t (pos_rpow_deriv hβ (1 - t ^ 2)) h1

private lemma dP_cont {β : ℝ} (hβ : 1 < β) : Continuous (dP β) :=
  (continuous_const.mul (base_cont.rpow_const fun _ => Or.inr (by linarith))).mul
    (continuous_const.mul continuous_id).neg

private lemma mean_value {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x ∈ Icc a b, |f' x| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  have h : ‖f b - f a‖ ≤ C * ‖b - a‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := f) (f' := f')
      (s := Icc a b) (fun x _ => (hf x).hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx)
      (convex_Icc a b) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have e : ‖b - a‖ = b - a := by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)]
  rw [e, Real.norm_eq_abs] at h
  exact h

private lemma trap_cell {β a b ε : ℝ} (hβ : 1 < β) (hab : a ≤ b)
    (hu : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |dP β x - dP β y| ≤ ε) :
    |GP β b - GP β a - (b - a) * (gP β a + gP β b) / 2| ≤ ε * (b - a) / 2 * (b - a) := by
  have hb : 0 ≤ β := by linarith
  have hφ : ∀ x, HasDerivAt (fun x => GP β x - (x - a) * (gP β a + gP β x) / 2)
      (gP β x - (1 * (gP β a + gP β x) + (x - a) * dP β x) / 2) x := fun x =>
    (GP_deriv hb x).sub
      ((((hasDerivAt_id x).sub_const a).mul ((gP_deriv hβ x).const_add (gP β a))).div_const 2)
  have hbound : ∀ x ∈ Icc a b,
      |gP β x - (1 * (gP β a + gP β x) + (x - a) * dP β x) / 2| ≤ ε * (b - a) / 2 := by
    intro x hx
    have hxa : a ≤ x := hx.1
    have hxb : x ≤ b := hx.2
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hu x hx x hx)
    have k := mean_value (f := fun y => gP β y - y * dP β x)
      (f' := fun y => dP β y - 1 * dP β x) (C := ε) hxa
      (fun y => (gP_deriv hβ y).sub ((hasDerivAt_id y).mul_const (dP β x)))
      (fun y hy => by
        have h := hu y ⟨hy.1, hy.2.trans hxb⟩ x hx
        simpa only [one_mul] using h)
    have k' : |(gP β x - x * dP β x) - (gP β a - a * dP β x)| ≤ ε * (x - a) := k
    have m : ε * (x - a) ≤ ε * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hε
    have k1 := (abs_le.1 k').1
    have k2 := (abs_le.1 k').2
    rw [abs_le]
    constructor <;> linarith
  have h := mean_value hab hφ hbound
  have e : GP β b - GP β a - (b - a) * (gP β a + gP β b) / 2
      = (GP β b - (b - a) * (gP β a + gP β b) / 2)
        - (GP β a - (a - a) * (gP β a + gP β a) / 2) := by ring
  rw [e]
  exact h

private lemma trap_sum {β h ε : ℝ} (hβ : 1 < β) (hh : 0 ≤ h)
    (hu : ∀ x ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) 2, |x - y| ≤ h → |dP β x - dP β y| ≤ ε) (N : ℕ) :
    h * N ≤ 2 →
    |GP β (h * N) - h * (∑ n ∈ Finset.range N, gP β (h * ((n : ℝ) + 1)) + 1 / 2 - gP β (h * N) / 2)|
      ≤ N * (ε * h / 2 * h) := by
  induction N with
  | zero =>
    intro _
    have h0 : GP β 0 = 0 := by simp [GP]
    simp [h0, gP_at_zero]
  | succ n ih =>
    intro hn
    rw [Nat.cast_add, Nat.cast_one] at hn ⊢
    have h1 : 0 ≤ h * (n : ℝ) := mul_nonneg hh (Nat.cast_nonneg n)
    have hn0 : h * (n : ℝ) ≤ 2 := by linarith
    have c := trap_cell (a := h * (n : ℝ)) (b := h * ((n : ℝ) + 1)) (ε := ε) hβ (by linarith)
      (fun x hx y hy => by
        have x1 : h * (n : ℝ) ≤ x := hx.1
        have x2 : x ≤ h * ((n : ℝ) + 1) := hx.2
        have y1 : h * (n : ℝ) ≤ y := hy.1
        have y2 : y ≤ h * ((n : ℝ) + 1) := hy.2
        refine hu x ⟨by linarith, by linarith⟩ y ⟨by linarith, by linarith⟩ (abs_le.2 ⟨?_, ?_⟩)
        · linarith
        · linarith)
    have e : h * ((n : ℝ) + 1) - h * (n : ℝ) = h := by ring
    rw [e] at c
    have i := ih hn0
    rw [Finset.sum_range_succ]
    have c1 := (abs_le.1 c).1
    have c2 := (abs_le.1 c).2
    have i1 := (abs_le.1 i).1
    have i2 := (abs_le.1 i).2
    rw [abs_le]
    constructor <;> linarith

theorem intervalDeficit_tendsto {β : ℝ} (hβ : 1 < β) :
    Tendsto (intervalDeficit β) atTop (𝓝 (1 / 2)) := by
  have hb : 0 < β := by linarith
  have hp : 0 < Real.pi := Real.pi_pos
  have huc : UniformContinuousOn (dP β) (Icc (0 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (dP_cont hβ).continuousOn
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  refine ⟨max Real.pi (Real.pi / δ + 1), fun l hl => ?_⟩
  have hl1 : Real.pi ≤ l := (le_max_left _ _).trans hl
  have hl2 : Real.pi / δ + 1 ≤ l := (le_max_right _ _).trans hl
  have hl0 : 0 < l := hp.trans_le hl1
  obtain ⟨h, hh⟩ : ∃ h, h = Real.pi / l := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; exact div_pos hp hl0
  have h1 : h ≤ 1 := by rw [hh]; exact (div_le_one hl0).2 hl1
  have h2 : h < δ := by
    have h3 : Real.pi < l * δ := (div_lt_iff₀ hδ).1 (by linarith)
    rw [hh, div_lt_iff₀ hl0]
    linarith
  have lp : l / Real.pi * h = 1 := by rw [hh]; field_simp
  have hlp : 0 < l / Real.pi := div_pos hl0 hp
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈l / Real.pi⌉₊ := ⟨_, rfl⟩
  have hN1 : 1 ≤ h * (N : ℝ) := by
    have h3 : l / Real.pi ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
    have h4 := mul_le_mul_of_nonneg_left h3 h0.le
    linarith
  have hN2 : h * (N : ℝ) ≤ 2 := by
    have h3 : (N : ℝ) < l / Real.pi + 1 := by rw [hN]; exact Nat.ceil_lt_add_one hlp.le
    have h4 := mul_le_mul_of_nonneg_left h3.le h0.le
    linarith
  have t := trap_sum (ε := ε / 2) hβ h0.le (fun x hx y hy hxy => by
    have h3 := hδ' x hx y hy (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at h3
    exact h3.le) N hN2
  rw [gP_zero hb hN1] at t
  rw [Real.dist_eq, deficit_eq hb hl0 hh N hN1]
  have e : l / Real.pi * GP β (h * N) - ∑ n ∈ Finset.range N, gP β (h * ((n : ℝ) + 1)) - 1 / 2
      = l / Real.pi * (GP β (h * N)
        - h * (∑ n ∈ Finset.range N, gP β (h * ((n : ℝ) + 1)) + 1 / 2 - 0 / 2)) := by
    linear_combination (∑ n ∈ Finset.range N, gP β (h * ((n : ℝ) + 1)) + 1 / 2) * lp
  rw [e, abs_mul, abs_of_pos hlp]
  have k := mul_le_mul_of_nonneg_left t hlp.le
  have e2 : l / Real.pi * ((N : ℝ) * (ε / 2 * h / 2 * h)) = h * (N : ℝ) * (ε / 4) := by
    linear_combination (h * (N : ℝ)) * (ε / 4) * lp
  have k2 : h * (N : ℝ) * (ε / 4) ≤ 2 * (ε / 4) :=
    mul_le_mul_of_nonneg_right hN2 (by linarith)
  rw [e2] at k
  linarith

/-! ### The Weyl constants -/

private lemma weyl_line (γ : ℝ) : weylConst γ 1 = ∫ t : ℝ, gP γ (2 * Real.pi * t) := by
  have h1 := (PiLp.volume_preserving_toLp (Fin 1)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding
    (fun ξ : E 1 => (max (1 - kin ξ) 0) ^ γ)
  have h2 := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (fun t : ℝ => gP γ (2 * Real.pi * t))
  unfold weylConst
  refine h1.symm.trans (Eq.trans ?_ h2)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h3 : ‖(WithLp.toLp 2 x : E 1)‖ ^ 2 = (x 0) ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq _).trans (Fintype.sum_unique _)
  have e : (2 * Real.pi * ‖(WithLp.toLp 2 x : E 1)‖) ^ 2 = (2 * Real.pi * x 0) ^ 2 := by
    linear_combination (2 * Real.pi) ^ 2 * h3
  change (max (1 - (2 * Real.pi * ‖(WithLp.toLp 2 x : E 1)‖) ^ 2) 0) ^ γ
    = (max (1 - (2 * Real.pi * x 0) ^ 2) 0) ^ γ
  rw [e]

theorem weylConst_dim_one {β : ℝ} (hβ : 0 < β) :
    weylConst β 1 = 1 / Real.pi * ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ β := by
  have hp : 0 < Real.pi := Real.pi_pos
  have h1 : ∫ t : ℝ, gP β (2 * Real.pi * t) = |(2 * Real.pi)⁻¹| • ∫ y : ℝ, gP β y :=
    Measure.integral_comp_mul_left (gP β) (2 * Real.pi)
  have h2 : ∫ y : ℝ, gP β y = 2 * ∫ y in Ioi (0 : ℝ), gP β y := by
    refine Eq.trans ?_ (integral_comp_abs (f := gP β))
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (max (1 - y ^ 2) 0) ^ β = (max (1 - |y| ^ 2) 0) ^ β
    rw [sq_abs]
  have h3 : ∫ y in Ioi (0 : ℝ), gP β y = GP β 1 := by
    unfold GP
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx => hx.1) fun x hx => gP_zero hβ ?_
    by_contra hc
    exact hx.2 ⟨hx.1, (not_le.1 hc).le⟩
  have h4 : 0 < (2 * Real.pi)⁻¹ := inv_pos.2 (by linarith)
  rw [weyl_line β, GP_one, h1, h2, h3, abs_of_pos h4, smul_eq_mul]
  field_simp

private lemma kin_nonneg' {n : ℕ} (ξ : E n) : 0 ≤ kin ξ := sq_nonneg _

private lemma weyl_scale {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (a : ℝ) :
    ∫ ξ : E n, (max (a - kin ξ) 0) ^ γ = (max a 0) ^ (γ + (n : ℝ) / 2) * weylConst γ n := by
  have hn : 0 ≤ (n : ℝ) / 2 := div_nonneg (Nat.cast_nonneg n) (by norm_num)
  have hγn : γ + (n : ℝ) / 2 ≠ 0 := ne_of_gt (by linarith)
  rcases le_or_gt a 0 with ha | ha
  · have h : ∀ ξ : E n, (max (a - kin ξ) 0) ^ γ = 0 := by
      intro ξ
      have h1 := kin_nonneg' ξ
      rw [max_eq_right (by linarith), Real.zero_rpow hγ.ne']
    rw [max_eq_right ha, Real.zero_rpow hγn, zero_mul]
    simp only [h, integral_zero]
  · have hs : 0 < √a := Real.sqrt_pos.2 ha
    have hsn : 0 < (√a) ^ n := pow_pos hs n
    have h := Measure.integral_comp_smul (volume : Measure (E n))
      (fun ξ : E n => (max (a - kin ξ) 0) ^ γ) (√a)
    have e : ∀ ξ : E n, (max (a - kin (√a • ξ)) 0) ^ γ = a ^ γ * (max (1 - kin ξ) 0) ^ γ := by
      intro ξ
      have k : kin (√a • ξ) = a * kin ξ := by
        have h1 := Real.sq_sqrt ha.le
        unfold kin
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg a)]
        linear_combination (2 * Real.pi * ‖ξ‖) ^ 2 * h1
      rw [k, ← Real.mul_rpow ha.le (le_max_right _ _), mul_max_of_nonneg _ _ ha.le, mul_zero,
        mul_sub, mul_one]
    have h' : ∫ ξ : E n, (max (a - kin (√a • ξ)) 0) ^ γ = a ^ γ * weylConst γ n := by
      simp only [e]
      exact integral_const_mul _ _
    have h3 : a ^ γ * weylConst γ n
        = ((√a) ^ n)⁻¹ * ∫ ξ : E n, (max (a - kin ξ) 0) ^ γ := by
      have h4 := h'.symm.trans h
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 hsn), smul_eq_mul] at h4
      exact h4
    have p : (√a) ^ n = a ^ ((n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      congr 1
      ring
    have e2 : a ^ γ * (√a) ^ n * weylConst γ n = (√a) ^ n * (a ^ γ * weylConst γ n) := by ring
    rw [max_eq_left ha.le, Real.rpow_add ha, ← p, e2, h3, mul_inv_cancel_left₀ hsn.ne']

private def splitFun (γ : ℝ) (n : ℕ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  (max (1 - (2 * Real.pi) ^ 2 * (p.1 ^ 2 + ∑ i, p.2 i ^ 2)) 0) ^ γ

private lemma splitFun_integrable {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    Integrable (splitFun γ n) (volume.prod volume) := by
  have hsum : Continuous fun p : ℝ × (Fin n → ℝ) => ∑ i, p.2 i ^ 2 :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2
  have hbase : Continuous fun p : ℝ × (Fin n → ℝ) =>
      max (1 - (2 * Real.pi) ^ 2 * (p.1 ^ 2 + ∑ i, p.2 i ^ 2)) 0 :=
    (continuous_const.sub (continuous_const.mul ((continuous_fst.pow 2).add hsum))).max
      continuous_const
  have hc : Continuous (splitFun γ n) := hbase.rpow_const fun _ => Or.inr hγ.le
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × (Fin n → ℝ)) 1) fun p hp => ?_)
  have hS0 : 0 ≤ ∑ i, p.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hp0 : 0 ≤ p.1 ^ 2 := sq_nonneg _
  have q : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have key : 1 - (2 * Real.pi) ^ 2 * (p.1 ^ 2 + ∑ i, p.2 i ^ 2) ≤ 0 := by
    by_contra hcon
    have hcon' := not_le.1 hcon
    have m : 1 * (p.1 ^ 2 + ∑ i, p.2 i ^ 2) ≤ (2 * Real.pi) ^ 2 * (p.1 ^ 2 + ∑ i, p.2 i ^ 2) :=
      mul_le_mul_of_nonneg_right q (add_nonneg hp0 hS0)
    apply hp
    rw [mem_closedBall_zero_iff]
    refine norm_prod_le_iff.2 ⟨?_, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_⟩
    · rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · have hi : p.2 i ^ 2 ≤ ∑ j, p.2 j ^ 2 :=
        Finset.single_le_sum (f := fun j => p.2 j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  unfold splitFun
  rw [max_eq_right key, Real.zero_rpow hγ.ne']

private lemma weyl_split (γ : ℝ) (n : ℕ) :
    weylConst γ (n + 1) = ∫ p : ℝ × (Fin n → ℝ), splitFun γ n p := by
  have h1 := (PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
    (fun ξ : E (n + 1) => (max (1 - kin ξ) 0) ^ γ)
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).integral_comp'
    (splitFun γ n)
  unfold weylConst
  refine h1.symm.trans (Eq.trans ?_ h2)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h3 : ‖(WithLp.toLp 2 x : E (n + 1))‖ ^ 2
      = (x 0) ^ 2 + ∑ i : Fin n, (x (Fin.succAbove 0 i)) ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq _).trans (Fin.sum_univ_succAbove _ 0)
  have e : 1 - (2 * Real.pi * ‖(WithLp.toLp 2 x : E (n + 1))‖) ^ 2
      = 1 - (2 * Real.pi) ^ 2 * ((x 0) ^ 2 + ∑ i : Fin n, (x (Fin.succAbove 0 i)) ^ 2) := by
    linear_combination -(2 * Real.pi) ^ 2 * h3
  change (max (1 - (2 * Real.pi * ‖(WithLp.toLp 2 x : E (n + 1))‖) ^ 2) 0) ^ γ
    = (max (1 - (2 * Real.pi) ^ 2
        * ((x 0) ^ 2 + ∑ i : Fin n, (x (Fin.succAbove 0 i)) ^ 2)) 0) ^ γ
  rw [e]

private lemma splitFun_inner {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (a : ℝ) :
    ∫ y : Fin n → ℝ, splitFun γ n (a, y)
      = gP (γ + (n : ℝ) / 2) (2 * Real.pi * a) * weylConst γ n := by
  have h1 := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun ξ : E n => (max (1 - (2 * Real.pi * a) ^ 2 - kin ξ) 0) ^ γ)
  refine Eq.trans ?_ (h1.trans (weyl_scale hγ n (1 - (2 * Real.pi * a) ^ 2)))
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h3 : ‖(WithLp.toLp 2 y : E n)‖ ^ 2 = ∑ i : Fin n, (y i) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  have e : 1 - (2 * Real.pi) ^ 2 * (a ^ 2 + ∑ i : Fin n, (y i) ^ 2)
      = 1 - (2 * Real.pi * a) ^ 2 - (2 * Real.pi * ‖(WithLp.toLp 2 y : E n)‖) ^ 2 := by
    linear_combination (2 * Real.pi) ^ 2 * h3
  change (max (1 - (2 * Real.pi) ^ 2 * (a ^ 2 + ∑ i : Fin n, (y i) ^ 2)) 0) ^ γ
    = (max (1 - (2 * Real.pi * a) ^ 2 - (2 * Real.pi * ‖(WithLp.toLp 2 y : E n)‖) ^ 2) 0) ^ γ
  rw [e]

theorem weylConst_factor {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    weylConst γ (n + 1) = weylConst γ n * weylConst (γ + n / 2) 1 := by
  have h1 : ∫ p : ℝ × (Fin n → ℝ), splitFun γ n p
      = ∫ a : ℝ, ∫ y : Fin n → ℝ, splitFun γ n (a, y) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod (splitFun γ n) (splitFun_integrable hγ n)
  have h2 : ∫ a : ℝ, ∫ y : Fin n → ℝ, splitFun γ n (a, y)
      = ∫ a : ℝ, gP (γ + (n : ℝ) / 2) (2 * Real.pi * a) * weylConst γ n :=
    integral_congr_ae (Eventually.of_forall fun a => splitFun_inner hγ n a)
  rw [weyl_split γ n, h1, h2, integral_mul_const, weyl_line (γ + (n : ℝ) / 2)]
  exact mul_comm _ _

end OptimalBalls

end
