-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.CubeAverage

/-! # Step 4 of the proof of Proposition 4.1: differentiation of the limit measure -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- The limit `r → 0`, then `κ → 0`, in terms of real functions. -/
private lemma real_limit {n : ℕ} (hn : 1 ≤ n) {s C₁ g L C : ℝ} (V q b : ℝ → ℝ)
    (hV : Tendsto (fun r : ℝ => V r / r ^ n) (𝓝[>] 0) (𝓝 0))
    (hq : Tendsto (fun r : ℝ => q r / (2 * r) ^ (n - 1)) (𝓝[>] 0) (𝓝 1))
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), b r ≤ C * (L * r) ^ (n - 1))
    (H : ∀ κ ∈ Ioc (0 : ℝ) (1 / 4), ∀ w : ℝ, 1 ≤ w → ∀ a : ℝ, 0 < a → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      s * (2 * (1 - 2 * κ) * r) ^ (n - 1) - C₁ * (1 / (w * κ) + κ) * r ^ (n - 1)
        - C₁ * w / (κ * r) * V r ≤ g * q r + a * b r) : s ≤ g := by
  obtain ⟨D, rfl⟩ : ∃ D, n = D + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hq hb H
  have key : ∀ κ ∈ Ioc (0 : ℝ) (1 / 4),
      s * (2 * (1 - 2 * κ)) ^ D - C₁ * (κ + κ) ≤ g * 2 ^ D + κ * (C * L ^ D) := by
    intro κ hκ
    have hκ0 : 0 < κ := hκ.1
    have hw : (1 : ℝ) ≤ 1 / κ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hκ.1, hκ.2]
    have hwκ : 1 / (1 / κ ^ 2 * κ) = κ := by
      field_simp
    have h1 := H κ hκ (1 / κ ^ 2) hw κ hκ0
    rw [hwκ] at h1
    have hl : Tendsto (fun r : ℝ => s * (2 * (1 - 2 * κ)) ^ D - C₁ * (κ + κ)
        - C₁ * (1 / κ ^ 2) / κ * (V r / r ^ (D + 1))) (𝓝[>] 0)
        (𝓝 (s * (2 * (1 - 2 * κ)) ^ D - C₁ * (κ + κ) - C₁ * (1 / κ ^ 2) / κ * 0)) :=
      tendsto_const_nhds.sub (hV.const_mul _)
    have hr : Tendsto (fun r : ℝ => g * 2 ^ D * (q r / (2 * r) ^ D) + κ * (C * L ^ D)) (𝓝[>] 0)
        (𝓝 (g * 2 ^ D * 1 + κ * (C * L ^ D))) :=
      (hq.const_mul _).add tendsto_const_nhds
    rw [mul_zero, sub_zero] at hl
    rw [mul_one] at hr
    refine le_of_tendsto_of_tendsto hl hr ?_
    filter_upwards [h1, hb, self_mem_nhdsWithin] with r hr1 hr2 hr0
    show s * (2 * (1 - 2 * κ)) ^ D - C₁ * (κ + κ) - C₁ * (1 / κ ^ 2) / κ * (V r / r ^ (D + 1))
      ≤ g * 2 ^ D * (q r / (2 * r) ^ D) + κ * (C * L ^ D)
    have hr0' : (0 : ℝ) < r := hr0
    have hp : 0 < r ^ D := pow_pos hr0' D
    refine le_of_mul_le_mul_right ?_ hp
    have e1 : C₁ * (1 / κ ^ 2) / (κ * r) * V r
        = C₁ * (1 / κ ^ 2) / κ * (V r / r ^ (D + 1)) * r ^ D := by
      rw [pow_succ r D]
      field_simp
    have e2 : g * q r = g * 2 ^ D * (q r / (2 * r) ^ D) * r ^ D := by
      rw [mul_pow]
      field_simp
    have e3 : κ * b r ≤ κ * (C * L ^ D) * r ^ D := by
      have := mul_le_mul_of_nonneg_left hr2 hκ0.le
      rw [mul_pow] at this
      linarith
    have e4 : s * (2 * (1 - 2 * κ) * r) ^ D = s * (2 * (1 - 2 * κ)) ^ D * r ^ D := by
      rw [mul_pow (2 * (1 - 2 * κ)) r D]
      ring
    rw [e1, e2, e4] at hr1
    linarith
  have hc1 : Continuous fun κ : ℝ => s * (2 * (1 - 2 * κ)) ^ D - C₁ * (κ + κ) := by fun_prop
  have hc2 : Continuous fun κ : ℝ => g * 2 ^ D + κ * (C * L ^ D) := by fun_prop
  have hl := (hc1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hr := (hc2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hfin : s * (2 * (1 - 2 * (0 : ℝ))) ^ D - C₁ * (0 + 0) ≤ g * 2 ^ D + 0 * (C * L ^ D) := by
    refine le_of_tendsto_of_tendsto hl hr ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with κ hκ
    exact key κ hκ
  have h2 : (0 : ℝ) < 2 ^ D := by positivity
  have h3 : s * 2 ^ D ≤ g * 2 ^ D := by
    have e1 : s * (2 * (1 - 2 * (0 : ℝ))) ^ D - C₁ * (0 + 0) = s * 2 ^ D := by
      rw [mul_zero, sub_zero, mul_one, add_zero, mul_zero, sub_zero]
    have e2 : g * 2 ^ D + 0 * (C * L ^ D) = g * 2 ^ D := by rw [zero_mul, add_zero]
    rw [e1, e2] at hfin
    exact hfin
  exact le_of_mul_le_mul_right h3 h2

/-- The arithmetic of `ℝ≥0∞` in the differentiation of measures. -/
private lemma enn_arith {N S T W M P : ℝ≥0∞} {a g : ℝ} (ha : 0 < a) (hg : 0 ≤ g) (hM : M ≠ ⊤) (hP : P ≠ ⊤)
    (h1 : S / M < ENNReal.ofReal (a / 2)) (h2 : T / M < ENNReal.ofReal (a / 2))
    (hN : N ≤ S + W) (hW : W ≤ T + ENNReal.ofReal g * P) :
    N.toReal ≤ g * P.toReal + a * M.toReal := by
  have ha2 : (0 : ℝ) ≤ a / 2 := by linarith
  have hpos : ENNReal.ofReal (a / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have e1 : S ≤ ENNReal.ofReal (a / 2) * M :=
    (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inr hpos)).1 h1.le
  have e2 : T ≤ ENNReal.ofReal (a / 2) * M :=
    (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inr hpos)).1 h2.le
  have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hP0 : 0 ≤ P.toReal := ENNReal.toReal_nonneg
  have e3 : ENNReal.ofReal (a / 2) * M = ENNReal.ofReal (a / 2 * M.toReal) := by
    rw [ENNReal.ofReal_mul ha2, ENNReal.ofReal_toReal hM]
  have e4 : ENNReal.ofReal g * P = ENNReal.ofReal (g * P.toReal) := by
    rw [ENNReal.ofReal_mul hg, ENNReal.ofReal_toReal hP]
  have hx : 0 ≤ a / 2 * M.toReal := mul_nonneg ha2 hM0
  have hy : 0 ≤ g * P.toReal := mul_nonneg hg hP0
  have hN' : N ≤ ENNReal.ofReal (a / 2 * M.toReal + (a / 2 * M.toReal + g * P.toReal)) := by
    rw [ENNReal.ofReal_add hx (add_nonneg hx hy), ENNReal.ofReal_add hx hy, ← e3, ← e4]
    exact hN.trans (add_le_add e1 (hW.trans (add_le_add e2 le_rfl)))
  have := ENNReal.toReal_le_of_le_ofReal (add_nonneg hx (add_nonneg hx hy)) hN'
  linarith

/-- Differentiation of `ν` with respect to `β`, for all measurable subsets of small balls. -/
private lemma diff_ae (β ν : Measure (E d)) [IsFiniteMeasure β] [IsFiniteMeasure ν] :
    ∀ᵐ x ∂β, ∀ a : ℝ, 0 < a → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ Q : Set (E d), MeasurableSet Q →
      Q ⊆ Metric.closedBall x r →
      ν.real Q ≤ (ν.rnDeriv β x).toReal * β.real Q + a * β.real (Metric.closedBall x r) := by
  have hLD : ν.HaveLebesgueDecomposition β := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hint : Integrable (fun x => (ν.rnDeriv β x).toReal) β := Measure.integrable_toReal_rnDeriv
  filter_upwards [(Besicovitch.vitaliFamily β).ae_eventually_measure_zero_of_singular
      (Measure.mutuallySingular_singularPart ν β),
    (Besicovitch.vitaliFamily β).ae_tendsto_lintegral_enorm_sub_div_of_integrable hint] with x h1 h2
  intro a ha
  have h1' := h1.comp (Besicovitch.tendsto_filterAt β x)
  have h2' := h2.comp (Besicovitch.tendsto_filterAt β x)
  have e : (0 : ℝ≥0∞) < ENNReal.ofReal (a / 2) := ENNReal.ofReal_pos.2 (by linarith)
  filter_upwards [(tendsto_order.1 h1').2 _ e, (tendsto_order.1 h2').2 _ e] with r hr1 hr2 Q hQm hQ
  simp only [Function.comp_apply] at hr1 hr2
  have hdec : ν Q = ν.singularPart β Q + ∫⁻ y in Q, ν.rnDeriv β y ∂β := by
    have h : ν Q = (ν.singularPart β + β.withDensity (ν.rnDeriv β)) Q :=
      congrArg (fun m : Measure (E d) => m Q) (@Measure.haveLebesgueDecomposition_add _ _ ν β hLD)
    rwa [Measure.add_apply, withDensity_apply _ hQm] at h
  have hN : ν Q ≤ ν.singularPart β (Metric.closedBall x r) + ∫⁻ y in Q, ν.rnDeriv β y ∂β := by
    rw [hdec]
    exact add_le_add (measure_mono hQ) le_rfl
  have hW : ∫⁻ y in Q, ν.rnDeriv β y ∂β
      ≤ (∫⁻ y in Metric.closedBall x r, ‖(ν.rnDeriv β y).toReal - (ν.rnDeriv β x).toReal‖ₑ ∂β)
        + ENNReal.ofReal (ν.rnDeriv β x).toReal * β Q := by
    calc ∫⁻ y in Q, ν.rnDeriv β y ∂β
        ≤ ∫⁻ y in Q, (‖(ν.rnDeriv β y).toReal - (ν.rnDeriv β x).toReal‖ₑ
            + ENNReal.ofReal (ν.rnDeriv β x).toReal) ∂β := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top ν β)] with y hy
          rw [← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg]
          refine (ENNReal.ofReal_toReal hy.ne).symm.le.trans ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have := le_abs_self ((ν.rnDeriv β y).toReal - (ν.rnDeriv β x).toReal)
          rw [Real.norm_eq_abs]
          linarith
      _ = (∫⁻ y in Q, ‖(ν.rnDeriv β y).toReal - (ν.rnDeriv β x).toReal‖ₑ ∂β)
            + ENNReal.ofReal (ν.rnDeriv β x).toReal * β Q := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ _ := add_le_add (lintegral_mono_set hQ) le_rfl
  exact enn_arith ha ENNReal.toReal_nonneg (measure_ne_top β _) (measure_ne_top β _) hr1 hr2 hN hW

/-- If the density is at least `s` on `S`, then `ν` has at least the mass `s β(S)`. -/
private lemma mass_lower (β ν : Measure (E d)) [IsFiniteMeasure β] [IsFiniteMeasure ν] {s : ℝ} (hs : 0 ≤ s)
    {S : Set (E d)} (hS : MeasurableSet S) (h : ∀ᵐ x ∂β, x ∈ S → s ≤ (ν.rnDeriv β x).toReal) :
    s * β.real S ≤ ν.real univ := by
  have h1 : ENNReal.ofReal s * β S ≤ ν univ := by
    calc ENNReal.ofReal s * β S = ∫⁻ _ in S, ENNReal.ofReal s ∂β := (setLIntegral_const S _).symm
      _ ≤ ∫⁻ x in S, ν.rnDeriv β x ∂β := by
          refine lintegral_mono_ae ?_
          filter_upwards [(ae_restrict_iff' hS).2 h] with x hx
          exact ENNReal.ofReal_le_of_le_toReal hx
      _ ≤ ν S := Measure.setLIntegral_rnDeriv_le S
      _ ≤ ν univ := measure_mono (subset_univ S)
  have h2 := ENNReal.toReal_mono (measure_ne_top ν univ) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs] at h2
  exact h2

/-- The limit measure, by Prokhorov's theorem along an ultrafilter. -/
private lemma limit_measure (μ : ℕ → Measure (E d)) (hfin : ∀ n, IsFiniteMeasure (μ n)) {m : ℝ}
    (hm : ∀ n, (μ n).real univ ≤ m) (ρ : ℝ) (P : ℕ → Prop) (hP : ∃ᶠ n in atTop, P n) :
    ∃ ν : Measure (E d), IsFiniteMeasure ν ∧
      (∀ a : ℝ, (∀ n, P n → (μ n).real (Metric.closedBall 0 ρ) ≤ a) → ν.real univ ≤ a) ∧
      (∀ F : Set (E d), IsClosed F → F ⊆ Metric.closedBall 0 ρ → ∀ b : ℝ,
        (∀ᶠ n in atTop, b ≤ (μ n).real F) → b ≤ ν.real F) := by
  haveI := hfin
  haveI hne : NeBot (atTop ⊓ 𝓟 {n | P n}) := Filter.frequently_mem_iff_neBot.1 hP
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop ⊓ 𝓟 {n | P n} := Ultrafilter.exists_le _
  have hU1 : (𝒰 : Filter ℕ) ≤ atTop := hU.trans inf_le_left
  have hU2 : ∀ᶠ n in (𝒰 : Filter ℕ), P n := (hU.trans inf_le_right) (mem_principal_self _)
  let ν : ℕ → FiniteMeasure (E d) := fun n => ⟨(μ n).restrict (Metric.closedBall 0 ρ), inferInstance⟩
  have hval : ∀ n (S : Set (E d)), MeasurableSet S →
      ((ν n : FiniteMeasure (E d)) : Measure (E d)) S = μ n (S ∩ Metric.closedBall 0 ρ) :=
    fun n S hS => Measure.restrict_apply hS
  have hmass : ∀ n, ((ν n).mass : ℝ≥0∞) = μ n (Metric.closedBall 0 ρ) := by
    intro n
    rw [FiniteMeasure.ennreal_mass, hval n univ MeasurableSet.univ, univ_inter]
  have hmassR : ∀ n, ((ν n).mass : ℝ) = (μ n).real (Metric.closedBall 0 ρ) := by
    intro n
    rw [measureReal_def, ← hmass n, ENNReal.coe_toReal]
  have hcomp := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (E := E d)
    (u := fun _ : ℕ => 0) (K := fun _ : ℕ => Metric.closedBall (0 : E d) ρ) (Real.toNNReal m)
    tendsto_const_nhds (fun _ => isCompact_closedBall 0 ρ) (Or.inr monotone_const)
  have hmem : ∀ n, ν n ∈ {κ : FiniteMeasure (E d) | κ.mass ≤ Real.toNNReal m ∧
      ∀ _ : ℕ, κ (Metric.closedBall (0 : E d) ρ)ᶜ ≤ 0} := by
    intro n
    rw [Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · refine NNReal.le_toNNReal_of_coe_le ?_
      rw [hmassR n]
      exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans (hm n)
    · intro _
      refine le_of_eq ((FiniteMeasure.null_iff_toMeasure_null _ _).2 ?_)
      rw [hval n _ Metric.isClosed_closedBall.measurableSet.compl, compl_inter_self, measure_empty]
  obtain ⟨ν0, -, hν0⟩ := isCompact_iff_ultrafilter_le_nhds.1 hcomp (𝒰.map ν)
    (le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' hmem)))
  have ht : Tendsto ν (𝒰 : Filter ℕ) (𝓝 ν0) := hν0
  refine ⟨(ν0 : Measure (E d)), inferInstance, ?_, ?_⟩
  · intro a ha
    have h1 : Tendsto (fun n => ((ν n).mass : ℝ)) (𝒰 : Filter ℕ) (𝓝 (ν0.mass : ℝ)) :=
      NNReal.tendsto_coe.2 ht.mass
    have h2 : ((ν0 : Measure (E d))).real univ = (ν0.mass : ℝ) := by
      rw [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    rw [h2]
    refine le_of_tendsto h1 ?_
    filter_upwards [hU2] with n hn
    rw [hmassR n]
    exact ha n hn
  · intro F hF hFK b hb
    have h1 := FiniteMeasure.limsup_measure_closed_le_of_tendsto ht hF
    have h2 : ENNReal.ofReal b
        ≤ limsup (fun n => ((ν n : FiniteMeasure (E d)) : Measure (E d)) F) (𝒰 : Filter ℕ) := by
      refine le_limsup_of_frequently_le (Eventually.frequently ?_)
      filter_upwards [hU1 hb] with n hn
      rw [hval n F hF.measurableSet, inter_eq_left.2 hFK]
      exact ENNReal.ofReal_le_of_le_toReal hn
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (h2.trans h1)

private lemma isClosed_closedCubeAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) : IsClosed (closedCubeAt p U r) := by
  have h : closedCubeAt p U r = ⋂ i, {y : E d | |U.symm (y - p) i| ≤ r} := by
    ext y
    simp [closedCubeAt]
  rw [h]
  refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
  have h1 : Continuous fun y : E d => U.symm (y - p) :=
    U.symm.continuous.comp (continuous_id.sub continuous_const)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp h1).abs

private lemma isOpen_cubeAt' (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) : IsOpen (cubeAt p U r) := by
  have h : cubeAt p U r = ⋂ i, {y : E d | |U.symm (y - p) i| < r} := by
    ext y
    simp [cubeAt, cube]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  have h1 : Continuous fun y : E d => U.symm (y - p) :=
    U.symm.continuous.comp (continuous_id.sub continuous_const)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp h1).abs

private lemma cubeAt_subset_closedBall (hd : 1 ≤ d) (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) {r : ℝ} (hr : 0 ≤ r) :
    cubeAt p U r ⊆ Metric.closedBall p (d * r) := by
  intro y hy
  have hy' : ∀ i, |U.symm (y - p) i| < r := hy
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ‖U.symm (y - p)‖ ^ 2 ≤ (d * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i, ‖U.symm (y - p) i‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy' i).le 2
      _ = d * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (d * r) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg r) (mul_nonneg (by linarith : (0 : ℝ) ≤ d)
          (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1))]
  have h2 : ‖U.symm (y - p)‖ ≤ d * r :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  rw [LinearIsometryEquiv.norm_map] at h2
  rwa [Metric.mem_closedBall, dist_eq_norm]

private lemma closedCubeAt_subset_cubeAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) {r r' : ℝ} (h : r' < r) :
    closedCubeAt p U r' ⊆ cubeAt p U r := by
  intro y hy
  have hy' : ∀ i, |U.symm (y - p) i| ≤ r' := hy
  have : ∀ i, |U.symm (y - p) i| < r := fun i => (hy' i).trans_lt h
  exact this

/-- If the measures `μ_n` satisfy the lower bound in small cubes, then in a large ball they have in the limit at least
the mass `s β(ℝ^d)`. -/
theorem lower_of_cubes [NeZero d] (hd : 2 ≤ d) {A : Set (E d)} (hA : MeasurableSet A) {β : Measure (E d)}
    [IsFiniteMeasure β]
    (hβ : ∀ᵐ x ∂β, ∃ U : E d ≃ₗᵢ[ℝ] E d,
        Tendsto (fun r : ℝ => volume.real (cubeAt x U r ∩ symmDiff A (halfAt x U)) / r ^ d) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun r : ℝ => β.real (cubeAt x U r) / (2 * r) ^ (d - 1)) (𝓝[>] 0) (𝓝 1) ∧
        ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), β.real (Metric.closedBall x r) ≤ C * r ^ (d - 1))
    {s C₁ : ℝ} (hs : 0 ≤ s) (hC₁ : 0 ≤ C₁) (μ : ℕ → Measure (E d)) (hfin : ∀ n, IsFiniteMeasure (μ n)) {m : ℝ}
    (hm : ∀ n, (μ n).real univ ≤ m)
    (hcube : ∀ κ ∈ Ioc (0 : ℝ) (1 / 4), ∀ w : ℝ, 1 ≤ w → ∀ r ∈ Ioc (0 : ℝ) 1, ∀ (p : E d) (U : E d ≃ₗᵢ[ℝ] E d),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        s * (2 * (1 - 2 * κ) * r) ^ (d - 1) - C₁ * (1 / (w * κ) + κ) * r ^ (d - 1)
          - C₁ * w / (κ * r) * volume.real (cubeAt p U r ∩ symmDiff A (halfAt p U)) - ε
        ≤ (μ n).real (closedCubeAt p U ((1 - κ / 2) * r))) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, ∀ᶠ n in atTop, s * β.real univ - ε ≤ (μ n).real (Metric.closedBall 0 ρ) := by
  intro ε hε
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  -- a ball with nearly the whole mass
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s * β.real univ - ε < s * β.real (Metric.ball (0 : E d) k) := by
    have hmono : Monotone fun k : ℕ => Metric.ball (0 : E d) (k : ℝ) :=
      fun i j hij => Metric.ball_subset_ball (by exact_mod_cast hij)
    have h0 : β (⋃ k : ℕ, Metric.ball (0 : E d) (k : ℝ)) = β univ := by rw [Metric.iUnion_ball_nat]
    have h1 : Tendsto (fun k : ℕ => β (Metric.ball (0 : E d) (k : ℝ))) atTop (𝓝 (β univ)) := by
      rw [← h0]
      exact tendsto_measure_iUnion_atTop hmono
    have h2 : Tendsto (fun k : ℕ => s * β.real (Metric.ball (0 : E d) k)) atTop (𝓝 (s * β.real univ)) :=
      ((ENNReal.tendsto_toReal (measure_ne_top β univ)).comp h1).const_mul s
    exact ((tendsto_order.1 h2).1 _ (by linarith)).exists
  refine ⟨k + d, ?_⟩
  by_contra hcon
  obtain ⟨ν, hνf, hν1, hν2⟩ := limit_measure μ hfin hm ((k : ℝ) + d)
    (fun n => ¬ s * β.real univ - ε ≤ (μ n).real (Metric.closedBall 0 ((k : ℝ) + d)))
    (Filter.not_eventually.1 hcon)
  haveI := hνf
  have hup : ν.real univ ≤ s * β.real univ - ε := hν1 _ fun n hn => (not_le.1 hn).le
  -- the lower bound for the limit measure
  have hlow : ∀ p ∈ Metric.ball (0 : E d) (k : ℝ), ∀ κ ∈ Ioc (0 : ℝ) (1 / 4), ∀ w : ℝ, 1 ≤ w →
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ U : E d ≃ₗᵢ[ℝ] E d,
      s * (2 * (1 - 2 * κ) * r) ^ (d - 1) - C₁ * (1 / (w * κ) + κ) * r ^ (d - 1)
          - C₁ * w / (κ * r) * volume.real (cubeAt p U r ∩ symmDiff A (halfAt p U))
        ≤ ν.real (cubeAt p U r) := by
    intro p hp κ hκ w hw r hr U
    have hlt : (1 - κ / 2) * r < r := by
      have := mul_pos hκ.1 hr.1
      linarith
    have hsub := closedCubeAt_subset_cubeAt p U hlt
    have hball : closedCubeAt p U ((1 - κ / 2) * r) ⊆ Metric.closedBall 0 ((k : ℝ) + d) := by
      refine (hsub.trans (cubeAt_subset_closedBall hd1 p U hr.1.le)).trans
        (Metric.closedBall_subset_closedBall' ?_)
      have h1 : dist p 0 < k := hp
      have h2 : (d : ℝ) * r ≤ d * 1 := mul_le_mul_of_nonneg_left hr.2 hd0.le
      linarith
    refine le_trans ?_ (measureReal_mono hsub (measure_ne_top ν _))
    refine le_of_forall_pos_le_add fun ε' hε' => ?_
    have := hν2 _ (isClosed_closedCubeAt p U _) hball _ (hcube κ hκ w hw r hr p U ε' hε')
    linarith
  -- the density is at least `s`
  have hdens : ∀ᵐ x ∂β, x ∈ Metric.ball (0 : E d) (k : ℝ) → s ≤ (ν.rnDeriv β x).toReal := by
    filter_upwards [hβ, diff_ae β ν] with x hx hdiff hxk
    obtain ⟨U, hV, hq, C, hC⟩ := hx
    have hscale : Tendsto (fun r : ℝ => (d : ℝ) * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Continuous fun r : ℝ => (d : ℝ) * r := continuous_const.mul continuous_id
        have h2 : Tendsto (fun r : ℝ => (d : ℝ) * r) (𝓝[>] 0) (𝓝 ((d : ℝ) * 0)) :=
          (h1.tendsto 0).mono_left nhdsWithin_le_nhds
        rwa [mul_zero] at h2
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos hd0 hr
    refine real_limit hd1 (C₁ := C₁) (L := (d : ℝ)) (C := C)
      (fun r => volume.real (cubeAt x U r ∩ symmDiff A (halfAt x U)))
      (fun r => β.real (cubeAt x U r)) (fun r => β.real (Metric.closedBall x (d * r))) hV hq
      (hscale.eventually hC) ?_
    intro κ hκ w hw a ha
    filter_upwards [hscale.eventually (hdiff a ha), Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r hr1 hr2
    exact (hlow x hxk κ hκ w hw r hr2 U).trans
      (hr1 _ (isOpen_cubeAt' x U r).measurableSet (cubeAt_subset_closedBall hd1 x U hr2.1.le))
  have := mass_lower β ν hs Metric.isOpen_ball.measurableSet hdens
  linarith

end OptimalBalls

end
