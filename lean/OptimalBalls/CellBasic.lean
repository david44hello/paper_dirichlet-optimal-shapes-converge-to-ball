-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.LayerCake

/-! # Cells: elementary facts -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

theorem contDiff_wall : ContDiff ℝ ∞ wall := by
  unfold wall
  have h : ContDiff ℝ ∞ Real.smoothTransition := by apply Real.smoothTransition.contDiff
  exact h.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem wall_nonneg (s : ℝ) : 0 ≤ wall s := by
  unfold wall
  apply Real.smoothTransition.nonneg

theorem wall_le_one (s : ℝ) : wall s ≤ 1 := by
  unfold wall
  apply Real.smoothTransition.le_one

theorem wall_eq_zero {s : ℝ} (hs : -(1 / 2) ≤ s) : wall s = 0 := by
  unfold wall
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem wall_eq_one {s : ℝ} (hs : s ≤ -1) : wall s = 1 := by
  unfold wall
  apply Real.smoothTransition.one_of_one_le
  linarith

theorem deriv_wall_bound : ∃ C : ℝ, 0 < C ∧ ∀ s, |deriv wall s| ≤ C ∧ (deriv wall s ≠ 0 → s ∈ Icc (-1 : ℝ) (-(1 / 2))) := by
  have hzero : ∀ s, s ∉ Icc (-1 : ℝ) (-(1 / 2)) → deriv wall s = 0 := by
    intro s hs
    rcases lt_or_ge s (-1) with hlt | hge
    · exact ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun t ht => wall_eq_one ht.le)).deriv
    · have hgt : -(1 / 2 : ℝ) < s := by
        by_contra hle
        exact hs ⟨hge, not_lt.mp hle⟩
      exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun t ht => wall_eq_zero ht.le)).deriv
  have hcont : Continuous (deriv wall) :=
    contDiff_wall.continuous_deriv (by first | (simp; done) | (norm_cast; simp))
  have hK : IsCompact (Icc (-1 : ℝ) (-(1 / 2))) := isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun s => ⟨?_, fun hne => by
    by_contra hs
    exact hne (hzero s hs)⟩⟩
  by_cases hs : s ∈ Icc (-1 : ℝ) (-(1 / 2))
  · simpa [Real.norm_eq_abs] using (hC s hs).trans (le_max_left C 1)
  · rw [hzero s hs, abs_zero]
    exact le_trans zero_le_one (le_max_right C 1)

/-- The flat cell, with `K = ∅`. -/
theorem exists_flat_cell [NeZero d] : ∃ c : Cell d, c.S = 1 ∧ c.K = ∅ ∧ c.n = 0 := by
  let p0 : E d →L[ℝ] ℝ :=
    ({ toFun := fun x : E d => x 0
       map_add' := fun _ _ => by simp
       map_smul' := fun _ _ => by simp } : E d →ₗ[ℝ] ℝ).toContinuousLinearMap
  refine ⟨{
    S := 1
    one_le := le_rfl
    O := halfSpace d
    isOpen_O := isOpen_Iio.preimage p0.continuous
    K := ∅
    isCompact_K := isCompact_empty
    K_subset := empty_subset _
    ψ := fun x => wall (x 0)
    smooth_ψ := contDiff_wall.comp p0.contDiff
    nonneg_ψ := fun x => wall_nonneg (x 0)
    le_one_ψ := fun x => wall_le_one (x 0)
    tsupport_ψ := by
      have hclosed : IsClosed {x : E d | x 0 ≤ -(1 / 2)} :=
        isClosed_Iic.preimage p0.continuous
      have hsub : Function.support (fun x : E d => wall (x 0)) ⊆ {x : E d | x 0 ≤ -(1 / 2)} := by
        intro x hx
        by_contra hlt
        exact hx (wall_eq_zero (le_of_lt (not_le.mp hlt)))
      exact (closure_minimal hsub hclosed).trans fun x hx => by
        change x 0 < 0
        change x 0 ≤ -(1 / 2) at hx
        linarith
    O_eq := fun _ _ => Iff.rfl
    ψ_eq := fun _ _ => rfl
    n := 0
    G := Fin.elim0
    smooth_G := fun l => Fin.elim0 l
    tsupport_G := fun l => Fin.elim0 l
    occ := Fin.elim0
    measurable_occ := fun l => Fin.elim0 l
    dom := fun _ _ h _ => by
      rw [Fin.sum_univ_zero]
      exact integral_nonneg fun x => mul_nonneg
        (sub_nonneg.mpr (by nlinarith [wall_nonneg (x 0), wall_le_one (x 0)])) (sq_nonneg _)
  }, rfl, rfl, rfl⟩

theorem seaDensity_mono {θ θ' : ℝ} (h : θ ≤ θ') : seaDensity d θ ≤ seaDensity d θ' := by
  unfold seaDensity
  refine measureReal_mono (fun ξ hξ => lt_of_lt_of_le hξ h) ?_
  have hsub : {ξ : E d | kin ξ < θ'} ⊆ Metric.ball 0 (max θ' 1) := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_zero_right]
    change (2 * Real.pi * ‖ξ‖) ^ 2 < θ' at hξ
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    rcases lt_or_ge ‖ξ‖ 1 with h1 | h1
    · exact lt_of_lt_of_le h1 (le_max_right _ _)
    · have h1' : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith
      have h2 : ‖ξ‖ ≤ (2 * Real.pi * ‖ξ‖) ^ 2 := by
        nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖ - 1)]
      exact lt_of_lt_of_le (lt_of_le_of_lt h2 hξ) (le_max_left _ _)
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) measure_ball_lt_top)

theorem Cell.integrable [NeZero d] (c : Cell d) {γ : ℝ} (hγ : 1 ≤ γ) :
    Integrable (fun θ => c.sea θ + c.states θ) (rieszMeasure γ) := by
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  have hS : 0 ≤ c.S := by linarith [c.one_le]
  have hcube_sub : cube d c.S ⊆ Metric.closedBall (0 : E d) (Real.sqrt ((d : ℝ) * c.S ^ 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, c.S ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : |x i| < c.S := hx i
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (x i)]
      _ = (d : ℝ) * c.S ^ 2 := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  have hK_ball : IsCompact (Metric.closedBall (0 : E d) (Real.sqrt ((d : ℝ) * c.S ^ 2))) :=
    isCompact_closedBall _ _
  have hcube_vol : volume (cube d c.S) < ⊤ :=
    lt_of_le_of_lt (measure_mono hcube_sub) measure_closedBall_lt_top
  haveI : IsFiniteMeasure (volume.restrict (cube d c.S)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hcube_vol⟩
  have hcont_gradSq : Continuous (gradSq c.ψ) := by
    unfold gradSq pd
    exact continuous_finsetSum Finset.univ fun i _ =>
      ((c.smooth_ψ.continuous_fderiv
        (by first | (simp; done) | (norm_cast; simp))).clm_apply continuous_const).norm.pow 2
  have h_int1 : IntegrableOn (gradSq c.ψ) (cube d c.S) :=
    (hcont_gradSq.continuousOn.integrableOn_compact hK_ball).mono_set hcube_sub
  have h_int2 : IntegrableOn (fun x => c.O.indicator 1 x - c.ψ x ^ 2) (cube d c.S) := by
    refine Integrable.sub ?_ ?_
    · exact (integrable_const (1 : ℝ)).indicator c.isOpen_O.measurableSet
    · exact ((c.smooth_ψ.continuous.pow 2).continuousOn.integrableOn_compact hK_ball).mono_set hcube_sub
  have hsea_eq : ∀ θ, c.sea θ =
      seaDensity d θ * (∫ x in cube d c.S, gradSq c.ψ x) +
      seaEnergy d θ * (∫ x in cube d c.S, (c.O.indicator 1 x - c.ψ x ^ 2)) := by
    intro θ
    unfold Cell.sea
    rw [integral_add (h_int1.const_mul _) (h_int2.const_mul _),
      integral_const_mul, integral_const_mul]
  have h_int_dens : Integrable (seaDensity d) (rieszMeasure γ) := by
    have hmono : Monotone (seaDensity d) := fun _ _ h => seaDensity_mono h
    refine (integrable_const (seaDensity d 1)).mono' hmono.measurable.aestronglyMeasurable ?_
    filter_upwards [rieszMeasure_ae γ] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ seaDensity d θ from ENNReal.toReal_nonneg)]
    exact seaDensity_mono hθ.2
  have h_int_en : Integrable (seaEnergy d) (rieszMeasure γ) := by
    have hIcc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
    obtain ⟨C, hC⟩ := hIcc.exists_bound_of_continuousOn
      (continuous_seaEnergy (d := d)).continuousOn
    refine (integrable_const C).mono' (continuous_seaEnergy (d := d)).aestronglyMeasurable ?_
    filter_upwards [rieszMeasure_ae γ] with θ hθ
    exact hC θ ⟨hθ.1.le, hθ.2⟩
  have hsea : Integrable c.sea (rieszMeasure γ) := by
    have heq : c.sea = fun θ =>
        seaDensity d θ * (∫ x in cube d c.S, gradSq c.ψ x) +
        seaEnergy d θ * (∫ x in cube d c.S, (c.O.indicator 1 x - c.ψ x ^ 2)) :=
      funext hsea_eq
    rw [heq]
    exact (h_int_dens.mul_const _).add (h_int_en.mul_const _)
  have hstates : Integrable c.states (rieszMeasure γ) := by
    unfold Cell.states
    suffices ∀ s : Finset (Fin c.n),
        Integrable (fun θ => ∑ l ∈ s, (c.occ l).indicator
          (fun θ => energy (c.G l) - θ * mass (c.G l)) θ) (rieszMeasure γ) from this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact integrable_const 0
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      refine Integrable.add ?_ ih
      have haff : Integrable (fun θ => energy (c.G a) - θ * mass (c.G a)) (rieszMeasure γ) := by
        refine (integrable_const (|energy (c.G a)| + |mass (c.G a)|)).mono'
          (continuous_const.sub (continuous_id.mul continuous_const)).aestronglyMeasurable ?_
        filter_upwards [rieszMeasure_ae γ] with θ hθ
        rw [Real.norm_eq_abs]
        have habs : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
        have htri : |energy (c.G a) - θ * mass (c.G a)| ≤ |energy (c.G a)| + |θ| * |mass (c.G a)| := by
          rw [← abs_mul]
          exact abs_sub _ _
        nlinarith [abs_nonneg (mass (c.G a))]
      exact haff.indicator (c.measurable_occ a)
  exact hsea.add hstates

end OptimalBalls

end
