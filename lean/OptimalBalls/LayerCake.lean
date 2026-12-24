-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Eigenvalues

/-! # Riesz means of order `γ ≥ 1` as integrals of Riesz means of order one -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ} {γ : ℝ}

/-- For `γ = 1` the measure is the point mass at `1`. -/
private theorem rieszMeasure_one : rieszMeasure 1 = Measure.dirac 1 := by
  unfold rieszMeasure
  first
    | exact if_pos rfl
    | simp

private theorem rieszMeasure_ne (h : γ ≠ 1) : rieszMeasure γ =
    (volume.restrict (Ioo 0 1)).withDensity
      fun θ => ENNReal.ofReal (γ * (γ - 1) * (1 - θ) ^ (γ - 2)) := by
  unfold rieszMeasure
  first
    | exact if_neg h
    | simp [h]

private theorem dens_nonneg (hγ : 1 ≤ γ) {θ : ℝ} (hθ : θ < 1) :
    0 ≤ γ * (γ - 1) * (1 - θ) ^ (γ - 2) :=
  mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg (by linarith) _)

/-- The fundamental theorem of calculus for a nonnegative derivative on an open interval. -/
private theorem ftc_nonneg {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : Continuous F)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hf : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    IntegrableOn f (Ioo a b) ∧ ∫ x in Ioo a b, f x = F b - F a := by
  have h1 : IntegrableOn f (Ioc a b) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc.continuousOn hd hf
  refine ⟨h1.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 h1)

private theorem continuous_one_sub_rpow {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun θ : ℝ => (1 - θ) ^ p := by
  have h : Continuous fun θ : ℝ => 1 - θ := continuous_const.sub continuous_id
  exact h.rpow_const fun _ => Or.inr hp

private theorem hasDerivAt_one_sub_rpow (p : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun θ : ℝ => (1 - θ) ^ p) (-1 * p * (1 - x) ^ (p - 1)) x := by
  have h0 : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx).ne'
  have h1 : HasDerivAt (fun θ : ℝ => 1 - θ) (-1) x := (hasDerivAt_id' x).const_sub 1
  exact h1.rpow_const (Or.inl h0)

/-- The density has the integral `γ`. -/
private theorem dens_integral (hγ : 1 < γ) :
    IntegrableOn (fun θ : ℝ => γ * (γ - 1) * (1 - θ) ^ (γ - 2)) (Ioo 0 1) ∧
    ∫ θ in Ioo (0 : ℝ) 1, γ * (γ - 1) * (1 - θ) ^ (γ - 2) = γ := by
  have hF : Continuous fun θ : ℝ => (-γ) * (1 - θ) ^ (γ - 1) :=
    continuous_const.mul (continuous_one_sub_rpow (by linarith))
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun θ : ℝ => (-γ) * (1 - θ) ^ (γ - 1))
      ((fun θ : ℝ => γ * (γ - 1) * (1 - θ) ^ (γ - 2)) x) x := by
    intro x hx
    have key : (-γ) * (-1 * (γ - 1) * (1 - x) ^ (γ - 1 - 1))
        = γ * (γ - 1) * (1 - x) ^ (γ - 2) := by
      rw [show γ - 1 - 1 = γ - 2 by ring]
      ring
    exact ((hasDerivAt_one_sub_rpow (γ - 1) hx.2).const_mul (-γ)).congr_deriv key
  have h := ftc_nonneg zero_le_one hF hd fun x hx => dens_nonneg hγ.le hx.2
  refine ⟨h.1, h.2.trans ?_⟩
  have h1 : (0 : ℝ) ^ (γ - 1) = 0 := Real.zero_rpow (sub_pos.2 hγ).ne'
  have h2 : (1 : ℝ) ^ (γ - 1) = 1 := Real.one_rpow _
  simp only [sub_self, sub_zero, h1, h2]
  ring

/-- The integral behind the layer cake formula. -/
private theorem dens_layer (hγ : 1 < γ) {e : ℝ} (he : e ≤ 1) :
    ∫ θ in Ioo e 1, (θ - e) * (γ * (γ - 1) * (1 - θ) ^ (γ - 2)) = (1 - e) ^ γ := by
  have hF1 : Continuous fun θ : ℝ => θ - e := continuous_id.sub continuous_const
  have hF2 : Continuous fun θ : ℝ => (θ - e) * (1 - θ) ^ (γ - 1) :=
    hF1.mul (continuous_one_sub_rpow (by linarith))
  have hF3 : Continuous fun θ : ℝ => (-γ) * ((θ - e) * (1 - θ) ^ (γ - 1)) :=
    continuous_const.mul hF2
  have hF : Continuous fun θ : ℝ => (-γ) * ((θ - e) * (1 - θ) ^ (γ - 1)) - (1 - θ) ^ γ :=
    hF3.sub (continuous_one_sub_rpow (by linarith))
  have hd : ∀ x ∈ Ioo e 1,
      HasDerivAt (fun θ : ℝ => (-γ) * ((θ - e) * (1 - θ) ^ (γ - 1)) - (1 - θ) ^ γ)
      ((fun θ : ℝ => (θ - e) * (γ * (γ - 1) * (1 - θ) ^ (γ - 2))) x) x := by
    intro x hx
    have h4 : HasDerivAt (fun θ : ℝ => θ - e) 1 x := (hasDerivAt_id' x).sub_const e
    have key : (-γ) * (1 * (1 - x) ^ (γ - 1)
          + (x - e) * (-1 * (γ - 1) * (1 - x) ^ (γ - 1 - 1)))
        - (-1 * γ * (1 - x) ^ (γ - 1))
        = (x - e) * (γ * (γ - 1) * (1 - x) ^ (γ - 2)) := by
      rw [show γ - 1 - 1 = γ - 2 by ring]
      ring
    exact (((h4.mul (hasDerivAt_one_sub_rpow (γ - 1) hx.2)).const_mul (-γ)).sub
      (hasDerivAt_one_sub_rpow γ hx.2)).congr_deriv key
  have h := ftc_nonneg he hF hd fun x hx =>
    mul_nonneg (sub_nonneg.2 hx.1.le) (dens_nonneg hγ.le hx.2)
  refine h.2.trans ?_
  have h1 : (0 : ℝ) ^ (γ - 1) = 0 := Real.zero_rpow (sub_pos.2 hγ).ne'
  have h2 : (0 : ℝ) ^ γ = 0 := Real.zero_rpow (zero_lt_one.trans hγ).ne'
  simp only [sub_self, h1, h2]
  ring

theorem rieszMeasure_univ (hγ : 1 ≤ γ) : rieszMeasure γ univ = ENNReal.ofReal γ := by
  rcases eq_or_lt_of_le hγ with h | h
  · rw [← h, rieszMeasure_one, ENNReal.ofReal_one]
    exact measure_univ
  · have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun θ : ℝ => γ * (γ - 1) * (1 - θ) ^ (γ - 2) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => dens_nonneg hγ hθ.2
    have hi : Integrable (fun θ : ℝ => γ * (γ - 1) * (1 - θ) ^ (γ - 2))
        (volume.restrict (Ioo (0 : ℝ) 1)) := (dens_integral h).1
    rw [rieszMeasure_ne h.ne', withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi hnn, (dens_integral h).2]

theorem isFiniteMeasure_rieszMeasure (hγ : 1 ≤ γ) : IsFiniteMeasure (rieszMeasure γ) := by
  constructor
  rw [rieszMeasure_univ hγ]
  exact ENNReal.ofReal_lt_top

theorem rieszMeasure_ae (γ : ℝ) : ∀ᵐ θ ∂(rieszMeasure γ), θ ∈ Ioc (0 : ℝ) 1 := by
  by_cases h : γ = 1
  · rw [h, rieszMeasure_one]
    first
      | exact (ae_dirac_iff (p := fun θ : ℝ => θ ∈ Ioc (0 : ℝ) 1) measurableSet_Ioc).2
          ⟨zero_lt_one, le_rfl⟩
      | simp
  · rw [rieszMeasure_ne h]
    have h1 : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) 1)), θ ∈ Ioc (0 : ℝ) 1 :=
      (ae_restrict_mem measurableSet_Ioo).mono fun θ hθ => ⟨hθ.1, hθ.2.le⟩
    exact h1.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private theorem layer_cake_aux (hγ : 1 ≤ γ) {e : ℝ} (he : 0 ≤ e) :
    (max (1 - e) 0) ^ γ = ∫ θ, max (θ - e) 0 ∂(rieszMeasure γ) := by
  rcases eq_or_lt_of_le hγ with h | h
  · rw [← h, rieszMeasure_one, integral_dirac, Real.rpow_one]
  · have m1 : Measurable fun θ : ℝ => 1 - θ := measurable_const.sub measurable_id
    have m2 : Measurable fun θ : ℝ => (1 - θ) ^ (γ - 2) := m1.pow_const _
    have m3 : Measurable fun θ : ℝ => γ * (γ - 1) * (1 - θ) ^ (γ - 2) :=
      m2.const_mul (γ * (γ - 1))
    have hm : Measurable fun θ : ℝ => ENNReal.ofReal (γ * (γ - 1) * (1 - θ) ^ (γ - 2)) :=
      m3.ennreal_ofReal
    have hlt : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ENNReal.ofReal (γ * (γ - 1) * (1 - θ) ^ (γ - 2)) < ⊤ :=
      ae_of_all _ fun _ => ENNReal.ofReal_lt_top
    have h0 : ∫ θ, max (θ - e) 0 ∂(rieszMeasure γ) = ∫ θ in Ioo (0 : ℝ) 1,
        (ENNReal.ofReal (γ * (γ - 1) * (1 - θ) ^ (γ - 2))).toReal • max (θ - e) 0 := by
      rw [rieszMeasure_ne h.ne']
      exact integral_withDensity_eq_integral_toReal_smul₀ hm.aemeasurable hlt _
    have h2 : ∫ θ in Ioo (0 : ℝ) 1,
          (ENNReal.ofReal (γ * (γ - 1) * (1 - θ) ^ (γ - 2))).toReal • max (θ - e) 0
        = ∫ θ in Ioo (0 : ℝ) 1, max (θ - e) 0 * (γ * (γ - 1) * (1 - θ) ^ (γ - 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      show (ENNReal.ofReal (γ * (γ - 1) * (1 - θ) ^ (γ - 2))).toReal • max (θ - e) 0
        = max (θ - e) 0 * (γ * (γ - 1) * (1 - θ) ^ (γ - 2))
      rw [ENNReal.toReal_ofReal (dens_nonneg hγ hθ.2), smul_eq_mul]
      exact mul_comm _ _
    rw [h0, h2]
    rcases le_total 1 e with h1 | h1
    · rw [max_eq_right (sub_nonpos.2 h1), Real.zero_rpow (zero_lt_one.trans h).ne']
      symm
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => ?_
      show max (θ - e) 0 * (γ * (γ - 1) * (1 - θ) ^ (γ - 2)) = 0
      rw [max_eq_right (sub_nonpos.2 (hθ.2.le.trans h1)), zero_mul]
    · have h6 : ∫ θ in Ioo (0 : ℝ) 1, max (θ - e) 0 * (γ * (γ - 1) * (1 - θ) ^ (γ - 2))
          = ∫ θ in Ioo e 1, max (θ - e) 0 * (γ * (γ - 1) * (1 - θ) ^ (γ - 2)) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
          (Ioo_subset_Ioo_left he) ?_
        rintro θ ⟨h3, h4⟩
        show max (θ - e) 0 * (γ * (γ - 1) * (1 - θ) ^ (γ - 2)) = 0
        have h5 : θ ≤ e := not_lt.1 fun hc => h4 ⟨hc, h3.2⟩
        rw [max_eq_right (sub_nonpos.2 h5), zero_mul]
      rw [h6, max_eq_left (sub_nonneg.2 h1), ← dens_layer h h1]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      show (θ - e) * (γ * (γ - 1) * (1 - θ) ^ (γ - 2))
        = max (θ - e) 0 * (γ * (γ - 1) * (1 - θ) ^ (γ - 2))
      rw [max_eq_left (sub_nonneg.2 hθ.1.le)]

theorem rieszMeasure_upper_pos (hγ : 1 ≤ γ) : 0 < (rieszMeasure γ).real (Icc (1 / 2) 1) := by
  haveI := isFiniteMeasure_rieszMeasure hγ
  rw [measureReal_def]
  refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
  have hz : ∀ᵐ θ ∂(rieszMeasure γ), θ ∉ Icc (1 / 2 : ℝ) 1 := measure_eq_zero_iff_ae_notMem.1 h0
  have h1 := layer_cake_aux hγ (e := 1 / 2) (by norm_num)
  have h2 : ∫ θ, max (θ - 1 / 2) 0 ∂(rieszMeasure γ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz, rieszMeasure_ae γ] with θ ha hb
    show max (θ - 1 / 2) 0 = 0
    have h5 : θ ≤ 1 / 2 := not_lt.1 fun hc => ha ⟨hc.le, hb.2⟩
    exact max_eq_right (sub_nonpos.2 h5)
  have h3 : 0 < (max (1 - 1 / 2 : ℝ) 0) ^ γ :=
    Real.rpow_pos_of_pos (lt_max_of_lt_left (by norm_num)) _
  exact h3.ne' (h1.trans h2)

theorem layer_cake (hγ : 1 ≤ γ) {e : ℝ} (he : 0 ≤ e) :
    (max (1 - e) 0) ^ γ = ∫ θ, max (θ - e) 0 ∂(rieszMeasure γ) := by
  exact layer_cake_aux hγ he

/-- A continuous function is integrable for `m_γ`. -/
private theorem integrable_riesz (hγ : 1 ≤ γ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (rieszMeasure γ) := by
  haveI := isFiniteMeasure_rieszMeasure hγ
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((rieszMeasure_ae γ).mono fun θ hθ => hC θ ⟨hθ.1.le, hθ.2⟩)

private theorem kin_nonneg' (ξ : E d) : 0 ≤ kin ξ := sq_nonneg _

private theorem continuous_kin' : Continuous (kin : E d → ℝ) := by
  show Continuous fun ξ : E d => (2 * Real.pi * ‖ξ‖) ^ 2
  have h : Continuous fun ξ : E d => 2 * Real.pi * ‖ξ‖ := continuous_const.mul continuous_norm
  exact h.pow 2

private theorem continuous_sub_max (e : ℝ) : Continuous fun θ : ℝ => max (θ - e) 0 := by
  have h : Continuous fun θ : ℝ => θ - e := continuous_id.sub continuous_const
  exact h.max continuous_const

private theorem continuous_sea (T : ℝ) : Continuous fun ξ : E d => max (T - kin ξ) 0 := by
  have h : Continuous fun ξ : E d => T - kin ξ := continuous_const.sub continuous_kin'
  exact h.max continuous_const

private theorem integrable_sea (T : ℝ) :
    Integrable (fun ξ : E d => max (T - kin ξ) 0) volume := by
  refine (continuous_sea (d := d) T).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E d) (|T| + 1)) fun ξ hξ => ?_
  rw [mem_closedBall_zero_iff, not_le] at hξ
  have aux : ∀ m : ℝ, 1 ≤ m → m ≤ m ^ 2 := fun m hm => by nlinarith
  have h0 : 0 ≤ (Real.pi - 3) * ‖ξ‖ :=
    mul_nonneg (sub_nonneg.2 Real.pi_gt_three.le) (norm_nonneg ξ)
  have h1 : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith [norm_nonneg ξ]
  have h2 : 2 * Real.pi * ‖ξ‖ ≤ (2 * Real.pi * ‖ξ‖) ^ 2 :=
    aux _ (by linarith [abs_nonneg T])
  have h3 : T ≤ kin ξ := by
    show T ≤ (2 * Real.pi * ‖ξ‖) ^ 2
    linarith [le_abs_self T]
  exact max_eq_right (sub_nonpos.2 h3)

private theorem norm_sub_max_le {θ T e : ℝ} (h : θ ≤ T) :
    ‖max (θ - e) 0‖ ≤ max (T - e) 0 := by
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le_max (by linarith) le_rfl

theorem continuous_seaEnergy : Continuous (seaEnergy d) := by
  refine continuous_iff_continuousAt.2 fun θ₀ => ?_
  show ContinuousAt (fun θ => ∫ ξ : E d, max (θ - kin ξ) 0) θ₀
  refine continuousAt_of_dominated (F := fun (θ : ℝ) (ξ : E d) => max (θ - kin ξ) 0)
    (bound := fun ξ : E d => max (θ₀ + 1 - kin ξ) 0) ?_ ?_ (integrable_sea _) ?_
  · exact Eventually.of_forall fun θ => (continuous_sea (d := d) θ).aestronglyMeasurable
  · filter_upwards [Iio_mem_nhds (lt_add_one θ₀)] with θ hθ
    exact ae_of_all _ fun ξ => norm_sub_max_le (mem_Iio.1 hθ).le
  · exact ae_of_all _ fun ξ => (continuous_sub_max (kin ξ)).continuousAt

theorem weylConst_eq (hγ : 1 ≤ γ) : weylConst γ d = ∫ θ, seaEnergy d θ ∂(rieszMeasure γ) := by
  haveI := isFiniteMeasure_rieszMeasure hγ
  have h1 : ∀ ξ : E d, (max (1 - kin ξ) 0) ^ γ = ∫ θ, max (θ - kin ξ) 0 ∂(rieszMeasure γ) :=
    fun ξ => layer_cake hγ (kin_nonneg' ξ)
  have hae : ∀ᵐ p ∂((volume : Measure (E d)).prod (rieszMeasure γ)), p.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (rieszMeasure_ae γ)
  have hc1 : Continuous fun p : E d × ℝ => kin p.1 := continuous_kin'.comp continuous_fst
  have hc2 : Continuous fun p : E d × ℝ => p.2 - kin p.1 := continuous_snd.sub hc1
  have hc : Continuous fun p : E d × ℝ => max (p.2 - kin p.1) 0 := hc2.max continuous_const
  have hb : Integrable (fun p : E d × ℝ => max (1 - kin p.1) 0)
      ((volume : Measure (E d)).prod (rieszMeasure γ)) :=
    (integrable_sea (d := d) 1).comp_fst (rieszMeasure γ)
  have hi : Integrable (fun p : E d × ℝ => max (p.2 - kin p.1) 0)
      ((volume : Measure (E d)).prod (rieszMeasure γ)) :=
    hb.mono' hc.aestronglyMeasurable (hae.mono fun p hp => norm_sub_max_le hp.2)
  have h2 : (∫ ξ : E d, (max (1 - kin ξ) 0) ^ γ)
      = ∫ ξ : E d, (∫ θ, max (θ - kin ξ) 0 ∂(rieszMeasure γ)) :=
    integral_congr_ae (ae_of_all _ h1)
  have h3 : (∫ ξ : E d, (∫ θ, max (θ - kin ξ) 0 ∂(rieszMeasure γ)))
      = ∫ θ, (∫ ξ : E d, max (θ - kin ξ) 0) ∂(rieszMeasure γ) :=
    integral_integral_swap (f := fun (ξ : E d) (θ : ℝ) => max (θ - kin ξ) 0) hi
  exact h2.trans h3

/-- Below a bound for the late eigenvalues the Riesz mean is a finite sum. -/
private theorem rieszMean_eq_sum {Ω : Set (E d)} {β T θ : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : ∀ k, N ≤ k → T ≤ dirichletEigenvalue Ω k) (hθ : θ ≤ T) :
    rieszMean β Ω θ = ∑ k ∈ Finset.range N, (max (θ - dirichletEigenvalue Ω k) 0) ^ β := by
  simp only [rieszMean_eq_tsum]
  refine tsum_eq_sum fun k hk => ?_
  have h := hN k (not_lt.1 fun h => hk (Finset.mem_range.2 h))
  rw [max_eq_right (sub_nonpos.2 (hθ.trans h)), Real.zero_rpow hβ.ne']

theorem continuous_rieszMean_one {Ω : Set (E d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) : Continuous (rieszMean 1 Ω) := by
  refine continuous_iff_continuousAt.2 fun θ₀ => ?_
  obtain ⟨N, hN⟩ := eigenvalue_large hd hΩ hne hvol (θ₀ + 1)
  have hc : Continuous fun θ : ℝ =>
      ∑ k ∈ Finset.range N, (max (θ - dirichletEigenvalue Ω k) 0) ^ (1 : ℝ) :=
    continuous_finsetSum _ fun k _ =>
      (continuous_sub_max (dirichletEigenvalue Ω k)).rpow_const fun _ => Or.inr zero_le_one
  refine hc.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (lt_add_one θ₀)] with θ hθ
  exact (rieszMean_eq_sum zero_lt_one hN (mem_Iio.1 hθ).le).symm

theorem rieszMean_eq {Ω : Set (E d)} (hd : 1 ≤ d) (hγ : 1 ≤ γ) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) : rieszMean γ Ω 1 = ∫ θ, rieszMean 1 Ω θ ∂(rieszMeasure γ) := by
  obtain ⟨N, hN⟩ := eigenvalue_large hd hΩ hne hvol 1
  have hi : ∀ k ∈ Finset.range N,
      Integrable (fun θ : ℝ => max (θ - dirichletEigenvalue Ω k) 0) (rieszMeasure γ) :=
    fun k _ => integrable_riesz hγ (continuous_sub_max _)
  have h : ∫ θ, rieszMean 1 Ω θ ∂(rieszMeasure γ)
      = ∫ θ, ∑ k ∈ Finset.range N, max (θ - dirichletEigenvalue Ω k) 0 ∂(rieszMeasure γ) := by
    refine integral_congr_ae ((rieszMeasure_ae γ).mono fun θ hθ => ?_)
    show rieszMean 1 Ω θ = ∑ k ∈ Finset.range N, max (θ - dirichletEigenvalue Ω k) 0
    rw [rieszMean_eq_sum zero_lt_one hN hθ.2]
    exact Finset.sum_congr rfl fun k _ => Real.rpow_one _
  rw [h, integral_finsetSum _ hi, rieszMean_eq_sum (zero_lt_one.trans_le hγ) hN le_rfl]
  exact Finset.sum_congr rfl fun k _ => layer_cake hγ (eigenvalue_nonneg Ω k)

/-- `𝒳_γ(Ω) = ∫ 𝒳_θ dm_γ(θ)`. -/
theorem excess_eq {Ω : Set (E d)} (hd : 1 ≤ d) (hγ : 1 ≤ γ) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) :
    Integrable (fun θ => seaEnergy d θ * volume.real Ω - rieszMean 1 Ω θ) (rieszMeasure γ) ∧
    excess γ Ω = ∫ θ, (seaEnergy d θ * volume.real Ω - rieszMean 1 Ω θ) ∂(rieszMeasure γ) := by
  have h1 : Integrable (fun θ => seaEnergy d θ * volume.real Ω) (rieszMeasure γ) :=
    integrable_riesz hγ (continuous_seaEnergy.mul continuous_const)
  have h2 : Integrable (fun θ => rieszMean 1 Ω θ) (rieszMeasure γ) :=
    integrable_riesz hγ (continuous_rieszMean_one hd hΩ hne hvol)
  refine ⟨h1.sub h2, ?_⟩
  unfold excess
  rw [integral_sub h1 h2, integral_mul_const, ← weylConst_eq hγ, ← rieszMean_eq hd hγ hΩ hne hvol]

end OptimalBalls

end
