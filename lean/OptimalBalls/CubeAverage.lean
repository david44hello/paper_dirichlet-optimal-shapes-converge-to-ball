-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.DensMass
public import OptimalBalls.LocalScale

/-! # Step 3 of the proof of Proposition 4.1: the lower bound in a cube -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- The closed cube with center `p`, axes `U e_i` and half side `r`. -/
def closedCubeAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) : Set (E d) := {y | ∀ i, |U.symm (y - p) i| ≤ r}


private lemma sum_apply_E {ι : Type*} (s : Finset ι) (f : ι → E d) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

private lemma euclidean_eq_sum_single (v : E d) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
  ext j
  rw [sum_apply_E]
  simp [PiLp.single_apply]

private lemma enn_mul_left {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := mul_le_mul' le_rfl h

private lemma enn_mul_right {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := mul_le_mul' h le_rfl

private lemma abs_apply_le_norm (v : E d) (i : Fin d) : |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc |v i| ^ 2 = ‖v i‖ ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ j : Fin d, ‖v j‖ ^ 2 :=
          Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [abs_nonneg (v i), norm_nonneg v]

private lemma clm_eq_sum_proj (L : E d →L[ℝ] ℝ) :
    L = ∑ i : Fin d, L (EuclideanSpace.single i 1) • (EuclideanSpace.proj i : E d →L[ℝ] ℝ) := by
  ext v
  conv_lhs => rw [euclidean_eq_sum_single v]
  rw [map_sum]
  simp [mul_comm]

private lemma measurable_finset_sum_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommMonoid β] [MeasurableAdd₂ β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Measurable (f i)) : Measurable fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Measurable fun x => ∑ i ∈ s, f i x :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact hfa.add hfs

private lemma continuous_finset_prod_aux {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a => ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous fun x => ∏ i ∈ s, f i x :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.prod_insert ha]
    exact hfa.mul hfs

private lemma pd_finset_sum {ι : Type*} (s : Finset ι) (h : ι → E d → ℝ) (i : Fin d) (x : E d)
    (hd : ∀ l ∈ s, DifferentiableAt ℝ (h l) x) :
    pd i (fun y => ∑ l ∈ s, h l y) x = ∑ l ∈ s, pd i (h l) x := by
  exact congrArg (fun L => L (EuclideanSpace.single i 1)) (fderiv_fun_sum hd) |>.trans
    (sum_apply _ _ _)

private lemma contDiff_norm_sq {u : E d → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => ‖u x‖ ^ 2) := by
  have heq : (fun x => ‖u x‖ ^ 2) = fun x => Complex.reCLM (u x) * Complex.reCLM (u x) +
      Complex.imCLM (u x) * Complex.imCLM (u x) := by
    ext x
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  rw [heq]
  have hre := Complex.reCLM.contDiff.comp hu
  have him := Complex.imCLM.contDiff.comp hu
  exact (hre.mul hre).add (him.mul him)

private lemma hasCompactSupport_norm_sq {u : E d → ℂ} (hcs : HasCompactSupport u) :
    HasCompactSupport (fun x => ‖u x‖ ^ 2) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hnt
  have huz : u x = 0 := by
    by_contra hne
    exact hnt (subset_tsupport u hne)
  exact hx (by simp [huz])

private lemma contDiff_pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E d → F} (hu : ContDiff ℝ ∞ u) (i : Fin d) :
    ContDiff ℝ ∞ (pd i u) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i 1)).contDiff.comp hf

private lemma hasCompactSupport_pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E d → F} (hcs : HasCompactSupport u) (i : Fin d) :
    HasCompactSupport (pd i u) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hnt
  have hzero : u =ᶠ[𝓝 x] fun _ => (0 : F) := by
    have hopen : IsOpen (tsupport u)ᶜ := isClosed_tsupport u |>.isOpen_compl
    filter_upwards [hopen.mem_nhds hnt] with y hy
    by_contra hne
    exact hy (subset_tsupport u hne)
  have hfd : fderiv ℝ u x = 0 := by
    rw [hzero.fderiv_eq]
    simp
  exact hx (by simp [pd, hfd])

private lemma contDiff_dens {Ω : Set (E d)} {ι : Type} [Fintype ι] {G : ι → E d → ℂ}
    (hG : IsBessel Ω G) : ContDiff ℝ ∞ (dens G) := by
  unfold dens
  exact ContDiff.sum fun l _ => contDiff_norm_sq (hG.mem l).1

private lemma hasCompactSupport_dens {Ω : Set (E d)} {ι : Type} [Fintype ι] {G : ι → E d → ℂ}
    (hG : IsBessel Ω G) : HasCompactSupport (dens G) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion fun l => (hG.mem l).2.1.isCompact) fun x hx => ?_
  by_contra hnt
  refine hx (Finset.sum_eq_zero fun l _ => ?_)
  have h0 : G l x = 0 := image_eq_zero_of_notMem_tsupport fun h => hnt (mem_iUnion.2 ⟨l, h⟩)
  simp [h0]

private lemma integrable_dens {Ω : Set (E d)} {ι : Type} [Fintype ι] {G : ι → E d → ℂ}
    (hG : IsBessel Ω G) : Integrable (dens G) :=
  (contDiff_dens hG).continuous.integrable_of_hasCompactSupport (hasCompactSupport_dens hG)

private lemma integrable_kinDens {Ω : Set (E d)} {ι : Type} [Fintype ι] {G : ι → E d → ℂ}
    (hG : IsBessel Ω G) : Integrable (kinDens G) := by
  unfold kinDens gradSq
  refine integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => ?_
  have hc : Continuous fun x => ‖pd i (G l) x‖ ^ 2 :=
    (contDiff_pd (hG.mem l).1 i).continuous.norm.pow 2
  have hcs : HasCompactSupport fun x => ‖pd i (G l) x‖ ^ 2 :=
    hasCompactSupport_norm_sq (hasCompactSupport_pd (hG.mem l).2.1 i)
  exact hc.integrable_of_hasCompactSupport hcs

private lemma integrable_pd_dens {Ω : Set (E d)} {ι : Type} [Fintype ι] {G : ι → E d → ℂ}
    (hG : IsBessel Ω G) (i : Fin d) : Integrable (pd i (dens G)) :=
  (contDiff_pd (contDiff_dens hG) i).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_pd (hasCompactSupport_dens hG) i)

private lemma measurable_pd_joint {X : Type*} [MeasurableSpace X] (F : X → E d → ℝ)
    (hF : ∀ a, ContDiff ℝ 1 (F a)) (hFm : Measurable fun q : X × E d => F q.1 q.2) (i : Fin d) :
    Measurable fun q : X × E d => pd i (F q.1) q.2 := by
  let e : E d := EuclideanSpace.single i 1
  let diffQ : ℕ → X × E d → ℝ := fun n q =>
    ((n : ℝ) + 1) * (F q.1 (q.2 + (((n : ℝ) + 1)⁻¹) • e) - F q.1 q.2)
  have hmeas : ∀ n, Measurable (diffQ n) := by
    intro n
    have hshift : Measurable fun q : X × E d => (q.1, q.2 + (((n : ℝ) + 1)⁻¹) • e) :=
      measurable_fst.prodMk (measurable_snd.add measurable_const)
    exact measurable_const.mul ((hFm.comp hshift).sub hFm)
  have htend : ∀ q : X × E d, Tendsto (fun n => diffQ n q) atTop (𝓝 (pd i (F q.1) q.2)) := by
    intro ⟨a, x⟩
    have hda : HasFDerivAt (F a) (fderiv ℝ (F a) x) x :=
      ((hF a).differentiable (by simp) x).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hcomp : HasDerivAt (fun t : ℝ => F a (x + t • e)) (pd i (F a) x) 0 := by
      exact hda.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hslope := hcomp.tendsto_slope_zero_right
    have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n => by simp only [mem_Ioi]; positivity)
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlim := hslope.comp hseq
    refine hlim.congr fun n => ?_
    simp [diffQ, e, smul_eq_mul]
  exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr htend)

private lemma pd_integral_eq {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (F : X → E d → ℝ) (hF : ∀ a, ContDiff ℝ 1 (F a)) (B : ℝ)
    (hFb : ∀ a x, |F a x| ≤ B ∧ ‖fderiv ℝ (F a) x‖ ≤ B)
    (hFm : Measurable fun q : X × E d => F q.1 q.2) (i : Fin d) (x₀ : E d) :
    pd i (fun x => ∫ a, F a x ∂P) x₀ = ∫ a, pd i (F a) x₀ ∂P := by
  have hF_meas_x : ∀ x, Measurable (fun a => F a x) := fun x =>
    hFm.comp (measurable_id.prodMk measurable_const)
  have hF_int : Integrable (fun a => F a x₀) P :=
    Integrable.mono' (integrable_const B) (hF_meas_x x₀).aestronglyMeasurable
      (ae_of_all P fun a => by simpa [Real.norm_eq_abs] using (hFb a x₀).1)
  have hpd_meas : ∀ j, Measurable (fun a => pd j (F a) x₀) := fun j =>
    (measurable_pd_joint F hF hFm j).comp (measurable_id.prodMk measurable_const)
  have hfderiv_meas : Measurable (fun a => fderiv ℝ (F a) x₀) := by
    have heq : (fun a => fderiv ℝ (F a) x₀) =
        fun a => ∑ j : Fin d, pd j (F a) x₀ • (EuclideanSpace.proj j : E d →L[ℝ] ℝ) := by
      ext a v
      simpa [pd] using congrFun (congrArg DFunLike.coe (clm_eq_sum_proj (fderiv ℝ (F a) x₀))) v
    rw [heq]
    exact measurable_finset_sum_aux Finset.univ fun j _ => (hpd_meas j).smul_const _
  have hfderiv_int : Integrable (fun a => fderiv ℝ (F a) x₀) P :=
    Integrable.mono' (integrable_const B) hfderiv_meas.aestronglyMeasurable
      (ae_of_all P fun a => (hFb a x₀).2)
  have hderiv : HasFDerivAt (fun x => ∫ a, F a x ∂P) (∫ a, fderiv ℝ (F a) x₀ ∂P) x₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) Filter.univ_mem
      (Eventually.of_forall fun x => (hF_meas_x x).aestronglyMeasurable)
      hF_int
      hfderiv_meas.aestronglyMeasurable
      (ae_of_all P fun a x _ => (hFb a x).2)
      (integrable_const B)
      (ae_of_all P fun a x _ => ((hF a).differentiable (by simp) x).hasFDerivAt)
  rw [pd, hderiv.fderiv]
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).integral_comp_comm hfderiv_int).symm

/-- The localization identity is linear in the cut-off, so it can be averaged over a probability measure. -/
theorem localEnergy_average {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι]
    {G : ι → E d → ℂ} (hG : IsBessel Ω G) (θ : ℝ) {X : Type} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (F : X → E d → ℝ) (hF : ∀ a, ContDiff ℝ 1 (F a)) (B : ℝ)
    (hFb : ∀ a x, |F a x| ≤ B ∧ ‖fderiv ℝ (F a) x‖ ≤ B) (hFm : Measurable fun q : X × E d => F q.1 q.2) :
    localEnergy θ Ω G (fun x => ∫ a, F a x ∂P) = ∫ a, localEnergy θ Ω G (F a) ∂P := by
  let a₀ : E d → ℝ := fun x => kinDens G x - θ * dens G x + seaEnergy d θ * Ω.indicator 1 x
  let b : Fin d → E d → ℝ := fun i x => pd i (dens G) x
  have hΩ_ind_int : Integrable (Ω.indicator (1 : E d → ℝ)) := by
    rw [integrable_indicator_iff hΩ]
    haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol.lt_top]⟩
    exact integrable_const (1 : ℝ)
  have ha₀_int : Integrable a₀ :=
    ((integrable_kinDens hG).sub ((integrable_dens hG).const_mul θ)).add
      (hΩ_ind_int.const_mul (seaEnergy d θ))
  have ha₀_meas : Measurable a₀ := by
    have hkin_m : Measurable (kinDens G) := by
      unfold kinDens gradSq
      exact measurable_finset_sum_aux _ fun l _ =>
        measurable_finset_sum_aux _ fun i _ =>
          ((contDiff_pd (hG.mem l).1 i).continuous.norm.pow 2).measurable
    exact (hkin_m.sub (measurable_const.mul (contDiff_dens hG).continuous.measurable)).add
      (measurable_const.mul (measurable_const.indicator hΩ))
  have hb_int : ∀ i, Integrable (b i) := fun i => integrable_pd_dens hG i
  have hb_meas : ∀ i, Measurable (b i) := fun i => (contDiff_pd (contDiff_dens hG) i).continuous.measurable
  have hpd_bound : ∀ i a x, |pd i (F a) x| ≤ B := by
    intro i a x
    calc |pd i (F a) x| = ‖fderiv ℝ (F a) x (EuclideanSpace.single i 1)‖ := by
          simp [pd, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (F a) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (F a) x‖ := by simp [PiLp.norm_single]
      _ ≤ B := (hFb a x).2
  have hpd_meas : ∀ i, Measurable fun q : X × E d => pd i (F q.1) q.2 :=
    fun i => measurable_pd_joint F hF hFm i
  have hstep : ∀ x,
      (∫ a, F a x ∂P) * a₀ x + 1 / 2 * ∑ i, pd i (fun y => ∫ a, F a y ∂P) x * b i x =
      ∫ a, (F a x * a₀ x + 1 / 2 * ∑ i, pd i (F a) x * b i x) ∂P := by
    intro x
    have h1 : (∫ a, F a x ∂P) * a₀ x = ∫ a, F a x * a₀ x ∂P := (integral_mul_const _ _).symm
    have h2 : ∀ i, pd i (fun y => ∫ a, F a y ∂P) x * b i x = ∫ a, pd i (F a) x * b i x ∂P := by
      intro i
      rw [pd_integral_eq P F hF B hFb hFm i x, integral_mul_const]
    have hInt1 : Integrable (fun a => F a x * a₀ x) P := by
      have hm : Measurable fun a => F a x * a₀ x :=
        (hFm.comp (measurable_id.prodMk measurable_const)).mul measurable_const
      refine Integrable.mono' (integrable_const (B * ‖a₀ x‖)) hm.aestronglyMeasurable
        (ae_of_all P fun a => ?_)
      rw [norm_mul, Real.norm_eq_abs (F a x)]
      exact mul_le_mul_of_nonneg_right (hFb a x).1 (norm_nonneg _)
    have hInt2i : ∀ i, Integrable (fun a => pd i (F a) x * b i x) P := by
      intro i
      have hm : Measurable fun a => pd i (F a) x * b i x :=
        ((hpd_meas i).comp (measurable_id.prodMk measurable_const)).mul measurable_const
      refine Integrable.mono' (integrable_const (B * ‖b i x‖)) hm.aestronglyMeasurable
        (ae_of_all P fun a => ?_)
      rw [norm_mul, Real.norm_eq_abs (pd i (F a) x)]
      exact mul_le_mul_of_nonneg_right (hpd_bound i a x) (norm_nonneg _)
    have hInt2 : Integrable (fun a => 1 / 2 * ∑ i, pd i (F a) x * b i x) P :=
      (integrable_finsetSum _ fun i _ => hInt2i i).const_mul (1 / 2)
    rw [h1]
    simp_rw [h2]
    rw [← integral_finsetSum _ fun i _ => hInt2i i, ← integral_const_mul, ← integral_add hInt1 hInt2]
  have hprod_int : Integrable (Function.uncurry fun x a =>
      F a x * a₀ x + 1 / 2 * ∑ i, pd i (F a) x * b i x) (volume.prod P) := by
    have hmeas : Measurable (Function.uncurry fun x a =>
        F a x * a₀ x + 1 / 2 * ∑ i, pd i (F a) x * b i x) := by
      have h1 : Measurable fun q : E d × X => F q.2 q.1 * a₀ q.1 :=
        (hFm.comp measurable_swap).mul (ha₀_meas.comp measurable_fst)
      have h2 : Measurable fun q : E d × X => 1 / 2 * ∑ i, pd i (F q.2) q.1 * b i q.1 :=
        measurable_const.mul <| measurable_finset_sum_aux Finset.univ fun i _ =>
          ((hpd_meas i).comp measurable_swap).mul ((hb_meas i).comp measurable_fst)
      exact h1.add h2
    let dom : E d → ℝ := fun x => B * ‖a₀ x‖ + 1 / 2 * ∑ i, B * ‖b i x‖
    have hdom_int : Integrable dom volume :=
      (ha₀_int.norm.const_mul B).add
        ((integrable_finsetSum _ fun i _ => (hb_int i).norm.const_mul B).const_mul (1 / 2))
    have hdom_prod : Integrable (fun q : E d × X => dom q.1) (volume.prod P) :=
      (hdom_int.mul_prod (integrable_const (1 : ℝ))).congr (ae_of_all _ fun q => by simp)
    refine Integrable.mono' hdom_prod hmeas.aestronglyMeasurable (ae_of_all _ fun ⟨x, a⟩ => ?_)
    have h1 : ‖F a x * a₀ x‖ ≤ B * ‖a₀ x‖ := by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hFb a x).1 (norm_nonneg _)
    have h2 : ‖1 / 2 * ∑ i, pd i (F a) x * b i x‖ ≤ 1 / 2 * ∑ i, B * ‖b i x‖ := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∑ i, pd i (F a) x * b i x‖
          ≤ ∑ i, ‖pd i (F a) x * b i x‖ := norm_sum_le _ _
        _ ≤ ∑ i, B * ‖b i x‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hpd_bound i a x) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  change ∫ x, ((∫ a, F a x ∂P) * a₀ x + 1 / 2 * ∑ i, pd i (fun y => ∫ a, F a y ∂P) x * b i x) =
    ∫ a, (∫ x, (F a x * a₀ x + 1 / 2 * ∑ i, pd i (F a) x * b i x)) ∂P
  simp_rw [hstep]
  exact integral_integral_swap hprod_int

/-! ### Geometry of cubes, the cut-offs, the radial bump -/

private lemma hasFDerivAt_symm_sub (U : E d ≃ₗᵢ[ℝ] E d) (c x : E d) :
    HasFDerivAt (fun y => U.symm (y - c)) (U.symm.toContinuousLinearMap : E d →L[ℝ] E d) x := by
  have h1 : HasFDerivAt (fun y : E d => y - c) (ContinuousLinearMap.id ℝ (E d)) x :=
    (hasFDerivAt_id x).sub_const c
  have h2 : HasFDerivAt (fun z : E d => U.symm z) (U.symm.toContinuousLinearMap : E d →L[ℝ] E d) (x - c) :=
    (U.symm.toContinuousLinearMap : E d →L[ℝ] E d).hasFDerivAt
  have h3 := h2.comp x h1
  rwa [ContinuousLinearMap.comp_id] at h3

private lemma gradSq_and_norm_fderiv {g : E d → ℝ} {c x : E d} {U : E d ≃ₗᵢ[ℝ] E d}
    (hg : DifferentiableAt ℝ g (U.symm (x - c))) :
    gradSq (fun y => g (U.symm (y - c))) x = gradSq g (U.symm (x - c)) ∧
    ‖fderiv ℝ g (U.symm (x - c))‖ ≤ Real.sqrt (gradSq g (U.symm (x - c))) := by
  let z := U.symm (x - c)
  let L : E d →L[ℝ] ℝ := fderiv ℝ g z
  let vL : E d := ∑ j : Fin d, L (EuclideanSpace.single j 1) • EuclideanSpace.single j 1
  have hvL_coord : ∀ i : Fin d, vL i = L (EuclideanSpace.single i 1) := by
    intro i
    simp only [vL]
    rw [sum_apply_E]
    simp [PiLp.single_apply]
  have hinner : ∀ w : E d, inner ℝ w vL = L w := by
    intro w
    conv_rhs => rw [euclidean_eq_sum_single w]
    rw [map_sum]
    simp only [vL, inner_sum, inner_smul_right, map_smul, smul_eq_mul,
      EuclideanSpace.inner_single_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have hnorm_vL_sq : ‖vL‖ ^ 2 = gradSq g z := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [gradSq, pd, L, hvL_coord]
  have hcomp : HasFDerivAt (fun y => g (U.symm (y - c))) (L.comp U.symm.toContinuousLinearMap) x := by
    exact hg.hasFDerivAt.comp x (hasFDerivAt_symm_sub U c x)
  constructor
  · have hcoord : ∀ i : Fin d, pd i (fun y => g (U.symm (y - c))) x = (U vL) i := by
      intro i
      rw [pd, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      change L (U.symm (EuclideanSpace.single i 1)) = (U vL) i
      rw [← hinner, ← U.inner_map_map, U.apply_symm_apply, real_inner_comm]
      simpa using EuclideanSpace.inner_single_right i (1 : ℝ) (U vL)
    calc gradSq (fun y => g (U.symm (y - c))) x
        = ∑ i : Fin d, ‖(U vL) i‖ ^ 2 := by simp only [gradSq, hcoord]
      _ = ‖U vL‖ ^ 2 := (EuclideanSpace.norm_sq_eq (U vL)).symm
      _ = ‖vL‖ ^ 2 := by rw [U.norm_map]
      _ = gradSq g z := hnorm_vL_sq
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w => ?_
    rw [← hinner w]
    have hcs := abs_real_inner_le_norm w vL
    rw [Real.norm_eq_abs]
    calc |inner ℝ w vL| ≤ ‖w‖ * ‖vL‖ := hcs
      _ = ‖vL‖ * ‖w‖ := mul_comm _ _
      _ = Real.sqrt (gradSq g z) * ‖w‖ := by
          rw [← hnorm_vL_sq, Real.sqrt_sq (norm_nonneg vL)]

private lemma cut_joint_continuous {w : ℝ} (hw : 0 < w) :
    Continuous fun q : ℝ × E d => cut q.1 w q.2 := by
  unfold cut cutEta
  refine Real.continuous_sin.comp (continuous_const.mul ?_)
  refine continuous_finset_prod_aux Finset.univ fun i _ => ?_
  have hc_coord : Continuous fun q : ℝ × E d => q.2 i :=
    (EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.comp continuous_snd
  have h1 : Continuous fun q : ℝ × E d =>
      Real.smoothTransition ((q.1 - q.2 i) / w - 1) :=
    Real.smoothTransition.continuous.comp
      (((continuous_fst.sub hc_coord).div_const w).sub continuous_const)
  have h2 : Continuous fun q : ℝ × E d =>
      Real.smoothTransition ((q.1 + q.2 i) / w - 1) :=
    Real.smoothTransition.continuous.comp
      (((continuous_fst.add hc_coord).div_const w).sub continuous_const)
  exact h1.mul h2

private lemma contDiff_cutAt {c : E d} {U : E d ≃ₗᵢ[ℝ] E d} {S w : ℝ} (hw : 0 < w) :
    ContDiff ℝ ∞ (cutAt c U S w) := by
  have haff : ContDiff ℝ ∞ (fun y : E d => U.symm (y - c)) :=
    U.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (cut_props hw).1.comp haff

private lemma cutAt_gradSq_eq {c : E d} {U : E d ≃ₗᵢ[ℝ] E d} {S w : ℝ} (hw : 0 < w) (x : E d) :
    gradSq (cutAt c U S w) x = gradSq (cut S w) (U.symm (x - c)) :=
  (gradSq_and_norm_fderiv ((cut_props (S := S) hw).1.differentiable (by simp) _)).1

private lemma norm_fderiv_cutAt_sq_le {c : E d} {U : E d ≃ₗᵢ[ℝ] E d} {S w Cg : ℝ} (hw : 0 < w)
    (hCg : ∀ z : E d, gradSq (cut S w) z ≤ Cg / w ^ 2) (x : E d) :
    ‖fderiv ℝ (fun y => cutAt c U S w y ^ 2) x‖ ≤ 2 * Real.sqrt (Cg / w ^ 2) := by
  let φ := cutAt c U S w
  have hφd : DifferentiableAt ℝ φ x := (contDiff_cutAt hw).differentiable (by simp) x
  have hsq : HasFDerivAt (fun y => φ y ^ 2) ((2 * φ x) • fderiv ℝ φ x) x := by
    have hmul := hφd.hasFDerivAt.mul hφd.hasFDerivAt
    have hfun : (fun y => φ y ^ 2) = fun y => φ y * φ y := by ext y; ring
    rw [hfun]
    convert hmul using 1
    rw [two_mul, add_smul]
  have hφ_nn : 0 ≤ φ x := (cut_props hw).2.1 _
  have hφ_le : φ x ≤ 1 := (cut_props hw).2.2.1 _
  have hfd_φ : ‖fderiv ℝ φ x‖ ≤ Real.sqrt (gradSq (cut S w) (U.symm (x - c))) := by
    have h1 := (gradSq_and_norm_fderiv ((cut_props (S := S) hw).1.differentiable (by simp) (U.symm (x - c)))).2
    have hcomp : HasFDerivAt φ ((fderiv ℝ (cut S w) (U.symm (x - c))).comp U.symm.toContinuousLinearMap) x := by
      exact ((cut_props hw).1.differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_symm_sub U c x)
    rw [hcomp.fderiv]
    calc ‖(fderiv ℝ (cut S w) (U.symm (x - c))).comp U.symm.toContinuousLinearMap‖
        ≤ ‖fderiv ℝ (cut S w) (U.symm (x - c))‖ * ‖U.symm.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (cut S w) (U.symm (x - c))‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
          simp [U.symm.norm_map]
      _ = ‖fderiv ℝ (cut S w) (U.symm (x - c))‖ := mul_one _
      _ ≤ Real.sqrt (gradSq (cut S w) (U.symm (x - c))) := h1
  rw [hsq.fderiv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc (2 * φ x) * ‖fderiv ℝ φ x‖
      ≤ 2 * Real.sqrt (gradSq (cut S w) (U.symm (x - c))) := by
        nlinarith [Real.sqrt_nonneg (gradSq (cut S w) (U.symm (x - c))), norm_nonneg (fderiv ℝ φ x)]
    _ ≤ 2 * Real.sqrt (Cg / w ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hCg _)) (by norm_num)

private lemma isClosed_closedCubeAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    IsClosed (closedCubeAt p U r) := by
  have heq : closedCubeAt p U r = ⋂ i : Fin d, {y : E d | |U.symm (y - p) i| ≤ r} := by
    ext y; simp [closedCubeAt]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
  exact ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.comp
    (U.symm.continuous.comp (continuous_id.sub continuous_const))).abs

private lemma isCompact_closedCubeAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    IsCompact (closedCubeAt p U r) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedCubeAt p U r) ?_
  refine Metric.isBounded_closedBall (x := p) (r := Real.sqrt ((d : ℝ) * r ^ 2)) |>.subset ?_
  intro y hy
  simp only [Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖y - p‖ ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    rw [← U.symm.norm_map (y - p), EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖U.symm (y - p) i‖ ^ 2
        ≤ ∑ _i : Fin d, r ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          have hi := hy i
          nlinarith [abs_nonneg (U.symm (y - p) i)]
      _ = (d : ℝ) * r ^ 2 := by simp
  calc ‖y - p‖ = Real.sqrt (‖y - p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((d : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsq

private lemma isOpen_cubeAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    IsOpen (cubeAt p U r) := by
  have heq : cubeAt p U r = ⋂ i : Fin d, {y : E d | |U.symm (y - p) i| < r} := by
    ext y; simp [cubeAt, cube]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => isOpen_lt ?_ continuous_const
  exact ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.comp
    (U.symm.continuous.comp (continuous_id.sub continuous_const))).abs

private lemma volume_box_eq (c : E d) (U : E d ≃ₗᵢ[ℝ] E d) (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) :
    volume {x : E d | ∀ i, |U.symm (x - c) i| ≤ a i} = ∏ i : Fin d, ENNReal.ofReal (2 * a i) := by
  have hm : MeasurableSet (Set.pi univ fun i : Fin d => Icc (-a i) (a i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h0 : MeasurePreserving (WithLp.ofLp : E d → Fin d → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have h1 : MeasurePreserving (fun x : E d => U.symm (x - c)) volume volume :=
    U.symm.measurePreserving.comp (measurePreserving_sub_right volume c)
  have h2 := (h0.comp h1).measure_preimage hm.nullMeasurableSet
  have e : {x : E d | ∀ i, |U.symm (x - c) i| ≤ a i} =
      ((WithLp.ofLp : E d → Fin d → ℝ) ∘ fun x : E d => U.symm (x - c)) ⁻¹'
        (Set.pi univ fun i : Fin d => Icc (-a i) (a i)) := by
    ext x
    exact ⟨fun h i _ => abs_le.1 (h i), fun h i => abs_le.2 (h i (mem_univ i))⟩
  rw [e, h2, volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.volume_Icc, sub_neg_eq_add, two_mul]

private lemma volume_closedCubeAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedCubeAt p U r) = ENNReal.ofReal ((2 * r) ^ d) := by
  have h := volume_box_eq p U (fun _ => r) (fun _ => hr)
  rw [closedCubeAt, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity)]

private lemma volume_cubeAt_le (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) {r : ℝ} (hr : 0 ≤ r) :
    volume (cubeAt p U r) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
  rw [← volume_closedCubeAt p U hr]
  exact measure_mono fun y hy i => (hy i).le

private lemma exists_radial_bump {ε₀ : ℝ} (hε : 0 < ε₀) :
    ∃ ζ : E d → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ (∀ y, 0 ≤ ζ y) ∧
      (∫ y, ζ y = 1) ∧ (∀ y, ε₀ ≤ ‖y‖ → ζ y = 0) := by
  let b : ContDiffBump (0 : E d) := ⟨ε₀ / 2, ε₀, by positivity, by linarith⟩
  have hb_int : Integrable b volume := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hb_pos : 0 < ∫ y, b y := by
    rw [integral_pos_iff_support_of_nonneg (fun y => b.nonneg) hb_int]
    have hsub : Metric.ball (0 : E d) (ε₀ / 2) ⊆ Function.support b := by
      intro y hy
      have h1 : b y = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp [Function.mem_support, h1]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by positivity)) (measure_mono hsub)
  refine ⟨fun y => (∫ z, b z)⁻¹ * b y, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul b.contDiff
  · exact b.hasCompactSupport.mul_left
  · intro y; exact mul_nonneg (inv_nonneg.mpr hb_pos.le) b.nonneg
  · rw [integral_const_mul, inv_mul_cancel₀ hb_pos.ne']
  · intro y hy
    have hz : b y = 0 := b.zero_of_le_dist (by simpa [b, dist_zero_right] using hy)
    simp [hz]

private lemma exists_bound_of_hasCompactSupport {V : Type*} [NormedAddCommGroup V]
    {h : E d → V} (hc : Continuous h) (hcs : HasCompactSupport h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖h z‖ ≤ M := by
  obtain ⟨C, hC⟩ := hcs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ tsupport h
  · exact (hC z hz).trans (le_max_left _ _)
  · have h0 : h z = 0 := by
      by_contra hne
      exact hz (subset_tsupport h hne)
    simp [h0]

/-! ### Convolution with a smooth function -/

private lemma contDiff_nat_conv {K : E d → ℝ} (hK : Integrable K) (n : ℕ) :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (h : E d → V), ContDiff ℝ ∞ h → HasCompactSupport h →
      ContDiff ℝ (n : WithTop ℕ∞) (fun x => ∫ u, K u • h (x - u)) := by
  induction n with
  | zero =>
    intro V _ _ _ h hh hcs
    rw [Nat.cast_zero, contDiff_zero]
    obtain ⟨M, hM0, hM⟩ := exists_bound_of_hasCompactSupport hh.continuous hcs
    refine continuous_of_dominated (bound := fun u => ‖K u‖ * M) ?_ ?_ (hK.norm.mul_const M) ?_
    · intro x
      exact hK.aestronglyMeasurable.smul
        (hh.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · intro x
      refine ae_of_all _ fun u => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · exact ae_of_all _ fun u =>
        continuous_const.smul (hh.continuous.comp (continuous_id.sub continuous_const))
  | succ n ih =>
    intro V _ _ _ h hh hcs
    have hfd_smooth : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
    have hfd_cs : HasCompactSupport (fderiv ℝ h) := by
      refine HasCompactSupport.of_support_subset_isCompact hcs ?_
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      by_contra hnt
      have hzero : h =ᶠ[𝓝 x] fun _ => (0 : V) := by
        filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnt] with y hy
        by_contra hne
        exact hy (subset_tsupport h hne)
      exact hx (by rw [hzero.fderiv_eq]; simp)
    obtain ⟨M, _, hM⟩ := exists_bound_of_hasCompactSupport hh.continuous hcs
    obtain ⟨M', _, hM'⟩ := exists_bound_of_hasCompactSupport hfd_smooth.continuous hfd_cs
    have hderiv : ∀ x₀ : E d, HasFDerivAt (fun x => ∫ u, K u • h (x - u))
        (∫ u, K u • fderiv ℝ h (x₀ - u)) x₀ := by
      intro x₀
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (s := univ)
        (F := fun x u => K u • h (x - u)) (F' := fun x u => K u • fderiv ℝ h (x - u))
        (bound := fun u => ‖K u‖ * M') Filter.univ_mem ?_ ?_ ?_ ?_ (hK.norm.mul_const M') ?_
      · exact Eventually.of_forall fun x => hK.aestronglyMeasurable.smul
          (hh.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · refine Integrable.mono' (hK.norm.mul_const M)
          (hK.aestronglyMeasurable.smul
            (hh.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun u => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
      · exact hK.aestronglyMeasurable.smul
          (hfd_smooth.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      · refine ae_of_all _ fun u x _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hM' _) (norm_nonneg _)
      · refine ae_of_all _ fun u x _ => ?_
        have h1 : HasFDerivAt (fun y => h (y - u)) (fderiv ℝ h (x - u)) x := by
          have h0 : HasFDerivAt (fun y : E d => y - u) (ContinuousLinearMap.id ℝ (E d)) x :=
            (hasFDerivAt_id x).sub_const u
          have h2 := ((hh.differentiable (by simp) (x - u)).hasFDerivAt).comp x h0
          rw [ContinuousLinearMap.comp_id] at h2
          exact h2
        exact h1.const_smul (K u)
    have hdiff : Differentiable ℝ (fun x => ∫ u, K u • h (x - u)) :=
      fun x => (hderiv x).differentiableAt
    have hfeq : fderiv ℝ (fun x => ∫ u, K u • h (x - u)) =
        fun x => ∫ u, K u • fderiv ℝ h (x - u) := by
      ext x v; rw [(hderiv x).fderiv]
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
    rw [hcast, contDiff_succ_iff_fderiv]
    refine ⟨hdiff, fun h => absurd h (by simp), ?_⟩
    rw [hfeq]
    exact ih (E d →L[ℝ] V) (fderiv ℝ h) hfd_smooth hfd_cs

private lemma contDiff_conv_smooth {K h : E d → ℝ} (hK : Integrable K) (hh : ContDiff ℝ ∞ h)
    (hcs : HasCompactSupport h) : ContDiff ℝ ∞ (fun x => ∫ u, K u * h (x - u)) := by
  rw [contDiff_infty]
  intro n
  simpa [smul_eq_mul] using contDiff_nat_conv hK n ℝ h hh hcs

private lemma fourier_conv_norm_le {K ζ : E d → ℝ} (hK : Integrable K) (hζ_cont : Continuous ζ)
    (hζ_int : Integrable ζ) (hζ_nn : ∀ y, 0 ≤ ζ y) (hζ_cs : HasCompactSupport ζ) (p q : E d) :
    ‖𝓕 (fun x => ((∫ u, K u * ζ (x - p - u) : ℝ) : ℂ)) q‖
      ≤ (∫ u, |K u|) * ‖𝓕 (fun y => (ζ y : ℂ)) q‖ := by
  obtain ⟨Mζ, _, hMζ⟩ := exists_bound_of_hasCompactSupport hζ_cont hζ_cs
  have hchar_norm : ∀ t : ℝ, ‖(Real.fourierChar t : ℂ)‖ = 1 := fun t =>
    mem_sphere_zero_iff_norm.mp (Real.fourierChar t).2
  have hg_swap : Integrable (fun w : E d × E d =>
      (Real.fourierChar (-inner ℝ w.2 q) : ℂ) * ((K w.1 : ℂ) * (ζ (w.2 - p - w.1) : ℂ)))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun w : E d × E d =>
        (Real.fourierChar (-inner ℝ w.2 q) : ℂ) * ((K w.1 : ℂ) * (ζ (w.2 - p - w.1) : ℂ)))
        (volume.prod volume) := by
      have h1 : Continuous fun w : E d × E d => (Real.fourierChar (-inner ℝ w.2 q) : ℂ) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          ((continuous_snd.inner continuous_const).neg))
      have h2 : AEStronglyMeasurable (fun w : E d × E d => (K w.1 : ℂ)) (volume.prod volume) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hK.aestronglyMeasurable).comp_fst
      have h3 : Continuous fun w : E d × E d => (ζ (w.2 - p - w.1) : ℂ) :=
        Complex.continuous_ofReal.comp
          (hζ_cont.comp ((continuous_snd.sub continuous_const).sub continuous_fst))
      exact h1.aestronglyMeasurable.mul (h2.mul h3.aestronglyMeasurable)
    rw [integrable_prod_iff hmeas]
    have hnorm_eq : ∀ u x : E d,
        ‖(Real.fourierChar (-inner ℝ x q) : ℂ) * ((K u : ℂ) * (ζ (x - p - u) : ℂ))‖ =
        |K u| * ζ (x - (p + u)) := by
      intro u x
      rw [norm_mul, norm_mul, hchar_norm, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hζ_nn _), sub_add_eq_sub_sub]
    constructor
    · refine ae_of_all _ fun u => ?_
      have h1 : Integrable (fun x => |K u| * ζ (x - (p + u))) volume :=
        (hζ_int.comp_sub_right (p + u)).const_mul |K u|
      have hm : AEStronglyMeasurable (fun x =>
          (Real.fourierChar (-inner ℝ x q) : ℂ) * ((K u : ℂ) * (ζ (x - p - u) : ℂ))) volume := by
        have hc1 : Continuous fun x : E d => (Real.fourierChar (-inner ℝ x q) : ℂ) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            ((continuous_id.inner continuous_const).neg))
        have hc2 : Continuous fun x : E d => (ζ (x - p - u) : ℂ) :=
          Complex.continuous_ofReal.comp
            (hζ_cont.comp ((continuous_id.sub continuous_const).sub continuous_const))
        exact hc1.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul hc2.aestronglyMeasurable)
      refine Integrable.mono' h1 hm (ae_of_all _ fun x => ?_)
      rw [hnorm_eq u x]
    · have heq : (fun u => ∫ x, ‖(Real.fourierChar (-inner ℝ x q) : ℂ) *
          ((K u : ℂ) * (ζ (x - p - u) : ℂ))‖) = fun u => |K u| * ∫ y, ζ y := by
        ext u
        simp_rw [hnorm_eq u]
        rw [integral_const_mul, integral_sub_right_eq_self]
      rw [heq]
      exact hK.abs.mul_const _
  have hg : Integrable (Function.uncurry fun x u : E d =>
      (Real.fourierChar (-inner ℝ x q) : ℂ) * ((K u : ℂ) * (ζ (x - p - u) : ℂ)))
      (volume.prod volume) := hg_swap.swap
  have hF_eq : 𝓕 (fun x => ((∫ u, K u * ζ (x - p - u) : ℝ) : ℂ)) q =
      (∫ u, (K u : ℂ) * (Real.fourierChar (-inner ℝ (p + u) q) : ℂ)) *
        𝓕 (fun y => (ζ y : ℂ)) q := by
    rw [Real.fourier_eq]
    have hstep1 : ∀ x : E d,
        Real.fourierChar (-inner ℝ x q) • ((∫ u, K u * ζ (x - p - u) : ℝ) : ℂ) =
        ∫ u, (Real.fourierChar (-inner ℝ x q) : ℂ) * ((K u : ℂ) * (ζ (x - p - u) : ℂ)) := by
      intro x
      have hint_u : Integrable (fun u => K u * ζ (x - p - u)) volume := by
        refine Integrable.mono' (hK.norm.mul_const Mζ)
          (hK.aestronglyMeasurable.mul
            (hζ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun u => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hMζ _) (norm_nonneg _)
      have hcast : ((∫ u, K u * ζ (x - p - u) : ℝ) : ℂ) =
          ∫ u, (K u : ℂ) * (ζ (x - p - u) : ℂ) := by
        rw [← integral_complex_ofReal]
        simp only [Complex.ofReal_mul]
      rw [hcast, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    simp_rw [hstep1]
    rw [integral_integral_swap hg]
    have hstep2 : ∀ u : E d,
        ∫ x, (Real.fourierChar (-inner ℝ x q) : ℂ) * ((K u : ℂ) * (ζ (x - p - u) : ℂ)) =
        ((K u : ℂ) * (Real.fourierChar (-inner ℝ (p + u) q) : ℂ)) * 𝓕 (fun y => (ζ y : ℂ)) q := by
      intro u
      rw [← integral_add_right_eq_self _ (p + u)]
      have hshift : ∀ y : E d,
          (Real.fourierChar (-inner ℝ (y + (p + u)) q) : ℂ) *
            ((K u : ℂ) * (ζ (y + (p + u) - p - u) : ℂ)) =
          ((K u : ℂ) * (Real.fourierChar (-inner ℝ (p + u) q) : ℂ)) *
            (Real.fourierChar (-inner ℝ y q) • (ζ y : ℂ)) := by
        intro y
        have hsub : y + (p + u) - p - u = y := by abel
        have hadd : -inner ℝ (y + (p + u)) q = -inner ℝ (p + u) q + (-inner ℝ y q) := by
          rw [inner_add_left]; ring
        rw [hsub, hadd, AddChar.map_add_eq_mul, Circle.coe_mul, Circle.smul_def, smul_eq_mul]
        ring
      simp_rw [hshift]
      rw [integral_const_mul, Real.fourier_eq]
    simp_rw [hstep2]
    rw [integral_mul_const]
  rw [hF_eq, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖∫ u, (K u : ℂ) * (Real.fourierChar (-inner ℝ (p + u) q) : ℂ)‖
      ≤ ∫ u, ‖(K u : ℂ) * (Real.fourierChar (-inner ℝ (p + u) q) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ u, |K u| := by
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        simp only [norm_mul, hchar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-! ### The energy of the occupied states -/

private lemma dens_occFam {N : ℕ} (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ) (θ : ℝ) (x : E d) :
    dens (occFam v occ θ) x = ∑ k : Fin N, (occ k).indicator (fun _ => ‖v k x‖ ^ 2) θ := by
  unfold dens
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : θ ∈ occ k <;> simp [occFam, hk]

private lemma kinDens_occFam {N : ℕ} (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ) (θ : ℝ) (x : E d) :
    kinDens (occFam v occ θ) x = ∑ k : Fin N, (occ k).indicator (fun _ => gradSq (v k) x) θ := by
  unfold kinDens
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : θ ∈ occ k
  · simp [occFam, hk]
  · simp only [occFam, Set.indicator_of_notMem hk]
    have h0 : (0 : E d → ℂ) = fun _ => 0 := rfl
    simp [gradSq, pd, h0]

private lemma pd_dens_occFam {Ω : Set (E d)} {N : ℕ} {v : Fin N → E d → ℂ} (hv : IsBessel Ω v)
    (occ : Fin N → Set ℝ) (θ : ℝ) (i : Fin d) (x : E d) :
    pd i (dens (occFam v occ θ)) x =
      ∑ k : Fin N, (occ k).indicator (fun _ => pd i (fun y => ‖v k y‖ ^ 2) x) θ := by
  have hd : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      DifferentiableAt ℝ (fun y => ‖occFam v occ θ k y‖ ^ 2) x := by
    intro k _
    exact (contDiff_norm_sq ((isBessel_occFam hv occ θ).mem k).1).differentiable (by simp) x
  have hsum := pd_finset_sum Finset.univ (fun k y => ‖occFam v occ θ k y‖ ^ 2) i x hd
  change pd i (fun y => ∑ k : Fin N, ‖occFam v occ θ k y‖ ^ 2) x = _
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : θ ∈ occ k
  · simp [occFam, hk]
  · simp only [occFam, Set.indicator_of_notMem hk]
    have h0 : (fun y : E d => ‖(0 : E d → ℂ) y‖ ^ 2) = fun _ => (0 : ℝ) := by ext y; simp
    simp [pd, h0]

private lemma localEnergy_occFam_eq {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤)
    {N : ℕ} {v : Fin N → E d → ℂ} (hv : IsBessel Ω v) (occ : Fin N → Set ℝ) (θ : ℝ)
    (g : E d → ℝ) (hg : ContDiff ℝ 1 g) (B : ℝ) (hgb : ∀ x, |g x| ≤ B ∧ ‖fderiv ℝ g x‖ ≤ B) :
    localEnergy θ Ω (occFam v occ θ) g =
      seaEnergy d θ * (∫ x, g x * Ω.indicator 1 x) +
      ∑ k : Fin N, (occ k).indicator (fun θ =>
        (∫ x, g x * gradSq (v k) x) - θ * (∫ x, g x * ‖v k x‖ ^ 2) +
          1 / 2 * ∑ i, ∫ x, pd i g x * pd i (fun y => ‖v k y‖ ^ 2) x) θ := by
  have hpd_b : ∀ i x, |pd i g x| ≤ B := by
    intro i x
    calc |pd i g x| = ‖fderiv ℝ g x (EuclideanSpace.single i 1)‖ := by
          simp [pd, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ g x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ g x‖ := by simp [PiLp.norm_single]
      _ ≤ B := (hgb x).2
  have hg_cont : Continuous g := hg.continuous
  have hpd_cont : ∀ i, Continuous (pd i g) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hg.continuous_fderiv (by simp))
  have hmul_int : ∀ {h : E d → ℝ}, Integrable h → Integrable (fun x => g x * h x) := by
    intro h hh
    refine Integrable.mono' (hh.norm.const_mul B)
      (hg_cont.aestronglyMeasurable.mul hh.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hgb x).1 (norm_nonneg _)
  have hpd_mul_int : ∀ i {h : E d → ℝ}, Integrable h → Integrable (fun x => pd i g x * h x) := by
    intro i h hh
    refine Integrable.mono' (hh.norm.const_mul B)
      ((hpd_cont i).aestronglyMeasurable.mul hh.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hpd_b i x) (norm_nonneg _)
  have hΩ_int : Integrable (Ω.indicator (1 : E d → ℝ)) := by
    rw [integrable_indicator_iff hΩ]
    haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol.lt_top]⟩
    exact integrable_const (1 : ℝ)
  have hv_grad_int : ∀ k, Integrable (gradSq (v k)) := by
    intro k
    refine integrable_finsetSum _ fun i _ => ?_
    exact ((contDiff_pd (hv.mem k).1 i).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hasCompactSupport_pd (hv.mem k).2.1 i))
  have hv_sq_int : ∀ k, Integrable (fun x => ‖v k x‖ ^ 2) := fun k =>
    (contDiff_norm_sq (hv.mem k).1).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hv.mem k).2.1)
  have hv_pdsq_int : ∀ k i, Integrable (pd i (fun y => ‖v k y‖ ^ 2)) := fun k i =>
    (contDiff_pd (contDiff_norm_sq (hv.mem k).1) i).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pd (hasCompactSupport_norm_sq (hv.mem k).2.1) i)
  have hint_sea : Integrable (fun x => g x * (seaEnergy d θ * Ω.indicator 1 x)) := by
    have : (fun x => g x * (seaEnergy d θ * Ω.indicator 1 x)) =
        fun x => seaEnergy d θ * (g x * Ω.indicator 1 x) := by ext x; ring
    rw [this]; exact (hmul_int hΩ_int).const_mul _
  have hint_k : ∀ k : Fin N, Integrable (fun x =>
      (occ k).indicator (fun _ => g x * gradSq (v k) x) θ -
      θ * (occ k).indicator (fun _ => g x * ‖v k x‖ ^ 2) θ +
      1 / 2 * ∑ i, (occ k).indicator (fun _ => pd i g x * pd i (fun y => ‖v k y‖ ^ 2) x) θ) := by
    intro k
    by_cases hk : θ ∈ occ k
    · simp only [Set.indicator_of_mem hk]
      exact ((hmul_int (hv_grad_int k)).sub ((hmul_int (hv_sq_int k)).const_mul θ)).add
        ((integrable_finsetSum _ fun i _ => hpd_mul_int i (hv_pdsq_int k i)).const_mul (1 / 2))
    · simp [hk]
  have hpoint : ∀ x : E d,
      g x * (kinDens (occFam v occ θ) x - θ * dens (occFam v occ θ) x +
        seaEnergy d θ * Ω.indicator 1 x) +
        1 / 2 * ∑ i, pd i g x * pd i (dens (occFam v occ θ)) x =
      g x * (seaEnergy d θ * Ω.indicator 1 x) +
        ∑ k : Fin N, ((occ k).indicator (fun _ => g x * gradSq (v k) x) θ -
          θ * (occ k).indicator (fun _ => g x * ‖v k x‖ ^ 2) θ +
          1 / 2 * ∑ i, (occ k).indicator (fun _ => pd i g x * pd i (fun y => ‖v k y‖ ^ 2) x) θ) := by
    intro x
    rw [kinDens_occFam, dens_occFam]
    simp_rw [pd_dens_occFam hv]
    have h1 : g x * ∑ k : Fin N, (occ k).indicator (fun _ => gradSq (v k) x) θ =
        ∑ k : Fin N, (occ k).indicator (fun _ => g x * gradSq (v k) x) θ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : θ ∈ occ k <;> simp [hk]
    have h2 : g x * (θ * ∑ k : Fin N, (occ k).indicator (fun _ => ‖v k x‖ ^ 2) θ) =
        ∑ k : Fin N, θ * (occ k).indicator (fun _ => g x * ‖v k x‖ ^ 2) θ := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : θ ∈ occ k <;> simp [hk]; ring
    have h3 : ∑ i : Fin d, pd i g x * ∑ k : Fin N,
          (occ k).indicator (fun _ => pd i (fun y => ‖v k y‖ ^ 2) x) θ =
        ∑ k : Fin N, ∑ i : Fin d,
          (occ k).indicator (fun _ => pd i g x * pd i (fun y => ‖v k y‖ ^ 2) x) θ := by
      calc ∑ i : Fin d, pd i g x * ∑ k : Fin N,
            (occ k).indicator (fun _ => pd i (fun y => ‖v k y‖ ^ 2) x) θ
          = ∑ i : Fin d, ∑ k : Fin N,
              (occ k).indicator (fun _ => pd i g x * pd i (fun y => ‖v k y‖ ^ 2) x) θ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : θ ∈ occ k <;> simp [hk]
        _ = _ := Finset.sum_comm
    calc g x * ((∑ k : Fin N, (occ k).indicator (fun _ => gradSq (v k) x) θ) -
            θ * (∑ k : Fin N, (occ k).indicator (fun _ => ‖v k x‖ ^ 2) θ) +
            seaEnergy d θ * Ω.indicator 1 x) +
          1 / 2 * ∑ i, pd i g x * ∑ k : Fin N,
            (occ k).indicator (fun _ => pd i (fun y => ‖v k y‖ ^ 2) x) θ
        = g x * (seaEnergy d θ * Ω.indicator 1 x) +
          (g x * ∑ k : Fin N, (occ k).indicator (fun _ => gradSq (v k) x) θ -
            g x * (θ * ∑ k : Fin N, (occ k).indicator (fun _ => ‖v k x‖ ^ 2) θ) +
            1 / 2 * ∑ i, pd i g x * ∑ k : Fin N,
              (occ k).indicator (fun _ => pd i (fun y => ‖v k y‖ ^ 2) x) θ) := by ring
      _ = g x * (seaEnergy d θ * Ω.indicator 1 x) +
          ((∑ k : Fin N, (occ k).indicator (fun _ => g x * gradSq (v k) x) θ) -
            (∑ k : Fin N, θ * (occ k).indicator (fun _ => g x * ‖v k x‖ ^ 2) θ) +
            1 / 2 * ∑ k : Fin N, ∑ i : Fin d,
              (occ k).indicator (fun _ => pd i g x * pd i (fun y => ‖v k y‖ ^ 2) x) θ) := by
          rw [h1, h2, h3]
      _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  unfold localEnergy
  simp_rw [hpoint]
  rw [integral_add hint_sea (integrable_finsetSum _ fun k _ => hint_k k),
    integral_finsetSum _ fun k _ => hint_k k]
  congr 1
  · have : (fun x => g x * (seaEnergy d θ * Ω.indicator 1 x)) =
        fun x => seaEnergy d θ * (g x * Ω.indicator 1 x) := by ext x; ring
    rw [this, integral_const_mul]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : θ ∈ occ k
    · simp only [Set.indicator_of_mem hk]
      have i1 : Integrable (fun x => g x * gradSq (v k) x - θ * (g x * ‖v k x‖ ^ 2)) :=
        (hmul_int (hv_grad_int k)).sub ((hmul_int (hv_sq_int k)).const_mul θ)
      have i2 : Integrable (fun x => 1 / 2 * ∑ i, pd i g x * pd i (fun y => ‖v k y‖ ^ 2) x) :=
        (integrable_finsetSum _ fun i _ => hpd_mul_int i (hv_pdsq_int k i)).const_mul _
      rw [integral_add i1 i2,
        integral_sub (hmul_int (hv_grad_int k)) ((hmul_int (hv_sq_int k)).const_mul θ),
        integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun i _ => hpd_mul_int i (hv_pdsq_int k i)]
    · simp [hk]

private lemma integrable_localEnergy_occFam_prod {γ : ℝ} (hγ : 1 ≤ γ)
    {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤)
    {N : ℕ} {v : Fin N → E d → ℂ} (hv : IsBessel Ω v) {occ : Fin N → Set ℝ}
    (hocc : ∀ k, MeasurableSet (occ k))
    {X : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (F : X → E d → ℝ) (hF : ∀ a, ContDiff ℝ 1 (F a)) (B : ℝ)
    (hFb : ∀ a x, |F a x| ≤ B ∧ ‖fderiv ℝ (F a) x‖ ≤ B)
    (hFm : Measurable fun q : X × E d => F q.1 q.2) :
    Integrable (Function.uncurry fun θ a => localEnergy θ Ω (occFam v occ θ) (F a))
      ((rieszMeasure γ).prod P) := by
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  have hB0 : 0 ≤ B := by
    have hne : Nonempty X := nonempty_of_isProbabilityMeasure P
    obtain ⟨a₀⟩ := hne
    exact (abs_nonneg (F a₀ 0)).trans (hFb a₀ 0).1
  have hpd_b : ∀ i a x, |pd i (F a) x| ≤ B := by
    intro i a x
    calc |pd i (F a) x| = ‖fderiv ℝ (F a) x (EuclideanSpace.single i 1)‖ := by
          simp [pd, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (F a) x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (F a) x‖ := by simp [PiLp.norm_single]
      _ ≤ B := (hFb a x).2
  have hpd_m : ∀ i, Measurable fun q : X × E d => pd i (F q.1) q.2 :=
    fun i => measurable_pd_joint F hF hFm i
  have hsec_meas : ∀ {H : X → E d → ℝ} {h : E d → ℝ},
      (Measurable fun q : X × E d => H q.1 q.2) → Measurable h →
      Measurable fun a : X => ∫ x, H a x * h x := by
    intro H h hHm hhm
    have hprod : StronglyMeasurable fun q : X × E d => H q.1 q.2 * h q.2 :=
      (hHm.mul (hhm.comp measurable_snd)).stronglyMeasurable
    exact hprod.integral_prod_right'.measurable
  have hsec_bdd : ∀ {H : X → E d → ℝ} {h : E d → ℝ},
      (Measurable fun q : X × E d => H q.1 q.2) → (∀ a x, |H a x| ≤ B) → Integrable h →
      ∀ a, ‖∫ x, H a x * h x‖ ≤ B * ∫ x, ‖h x‖ := by
    intro H h hHm hHb hh a
    calc ‖∫ x, H a x * h x‖
        ≤ ∫ x, ‖H a x * h x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, B * ‖h x‖ := by
          refine integral_mono ?_ (hh.norm.const_mul B) fun x => ?_
          · refine Integrable.mono' (hh.norm.const_mul B)
              ((hHm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
                hh.aestronglyMeasurable).norm (ae_of_all _ fun x => ?_)
            rw [norm_norm, norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hHb a x) (norm_nonneg _)
          · rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hHb a x) (norm_nonneg _)
      _ = B * ∫ x, ‖h x‖ := integral_const_mul _ _
  have hΩ_int : Integrable (Ω.indicator (1 : E d → ℝ)) := by
    rw [integrable_indicator_iff hΩ]
    haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol.lt_top]⟩
    exact integrable_const (1 : ℝ)
  have hv_grad_int : ∀ k, Integrable (gradSq (v k)) := by
    intro k
    refine integrable_finsetSum _ fun i _ => ?_
    exact ((contDiff_pd (hv.mem k).1 i).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hasCompactSupport_pd (hv.mem k).2.1 i))
  have hv_grad_meas : ∀ k, Measurable (gradSq (v k)) := fun k =>
    measurable_finset_sum_aux _ fun i _ =>
      ((contDiff_pd (hv.mem k).1 i).continuous.norm.pow 2).measurable
  have hv_sq_int : ∀ k, Integrable (fun x => ‖v k x‖ ^ 2) := fun k =>
    (contDiff_norm_sq (hv.mem k).1).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_norm_sq (hv.mem k).2.1)
  have hv_sq_meas : ∀ k, Measurable (fun x => ‖v k x‖ ^ 2) := fun k =>
    (contDiff_norm_sq (hv.mem k).1).continuous.measurable
  have hv_pdsq_int : ∀ k i, Integrable (pd i (fun y => ‖v k y‖ ^ 2)) := fun k i =>
    (contDiff_pd (contDiff_norm_sq (hv.mem k).1) i).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_pd (hasCompactSupport_norm_sq (hv.mem k).2.1) i)
  have hv_pdsq_meas : ∀ k i, Measurable (pd i (fun y => ‖v k y‖ ^ 2)) := fun k i =>
    (contDiff_pd (contDiff_norm_sq (hv.mem k).1) i).continuous.measurable
  obtain ⟨Msea, hMsea⟩ :=
    isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
      (continuous_seaEnergy (d := d)).continuousOn
  have hmeas_all : Measurable (Function.uncurry fun θ a => localEnergy θ Ω (occFam v occ θ) (F a)) := by
    have heq : (Function.uncurry fun θ a => localEnergy θ Ω (occFam v occ θ) (F a)) =
        fun q : ℝ × X =>
          seaEnergy d q.1 * (∫ x, F q.2 x * Ω.indicator 1 x) +
          ∑ k : Fin N, (occ k).indicator (fun θ =>
            (∫ x, F q.2 x * gradSq (v k) x) - θ * (∫ x, F q.2 x * ‖v k x‖ ^ 2) +
              1 / 2 * ∑ i, ∫ x, pd i (F q.2) x * pd i (fun y => ‖v k y‖ ^ 2) x) q.1 := by
      ext ⟨θ, a⟩
      exact localEnergy_occFam_eq hΩ hvol hv occ θ (F a) (hF a) B (hFb a)
    rw [heq]
    have h1 : Measurable fun q : ℝ × X => seaEnergy d q.1 * ∫ x, F q.2 x * Ω.indicator 1 x :=
      ((continuous_seaEnergy (d := d)).measurable.comp measurable_fst).mul
        ((hsec_meas hFm (measurable_const.indicator hΩ)).comp measurable_snd)
    refine h1.add (measurable_finset_sum_aux Finset.univ fun k _ => ?_)
    have hA : Measurable fun q : ℝ × X => ∫ x, F q.2 x * gradSq (v k) x :=
      (hsec_meas hFm (hv_grad_meas k)).comp measurable_snd
    have hB_m : Measurable fun q : ℝ × X => q.1 * ∫ x, F q.2 x * ‖v k x‖ ^ 2 :=
      measurable_fst.mul ((hsec_meas hFm (hv_sq_meas k)).comp measurable_snd)
    have hC : Measurable fun q : ℝ × X =>
        1 / 2 * ∑ i, ∫ x, pd i (F q.2) x * pd i (fun y => ‖v k y‖ ^ 2) x :=
      measurable_const.mul <| measurable_finset_sum_aux Finset.univ fun i _ =>
        (hsec_meas (H := fun a x => pd i (F a) x) (hpd_m i) (hv_pdsq_meas k i)).comp measurable_snd
    have hind : (fun q : ℝ × X => (occ k).indicator (fun θ =>
          (∫ x, F q.2 x * gradSq (v k) x) - θ * (∫ x, F q.2 x * ‖v k x‖ ^ 2) +
            1 / 2 * ∑ i, ∫ x, pd i (F q.2) x * pd i (fun y => ‖v k y‖ ^ 2) x) q.1) =
        (occ k ×ˢ (univ : Set X)).indicator (fun q : ℝ × X =>
          (∫ x, F q.2 x * gradSq (v k) x) - q.1 * (∫ x, F q.2 x * ‖v k x‖ ^ 2) +
            1 / 2 * ∑ i, ∫ x, pd i (F q.2) x * pd i (fun y => ‖v k y‖ ^ 2) x) := by
      ext ⟨θ, a⟩
      by_cases hk : θ ∈ occ k <;> simp [hk]
    rw [hind]
    exact ((hA.sub hB_m).add hC).indicator ((hocc k).prod MeasurableSet.univ)
  let Mbound : ℝ := max Msea 0 * (B * ∫ x, ‖Ω.indicator (1 : E d → ℝ) x‖) +
    ∑ k : Fin N, (B * (∫ x, ‖gradSq (v k) x‖) + B * (∫ x, ‖‖v k x‖ ^ 2‖) +
      1 / 2 * ∑ i, B * ∫ x, ‖pd i (fun y => ‖v k y‖ ^ 2) x‖)
  refine Integrable.mono' (integrable_const Mbound) hmeas_all.aestronglyMeasurable ?_
  have hae : ∀ᵐ q : ℝ × X ∂((rieszMeasure γ).prod P), q.1 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (rieszMeasure_ae γ)
  filter_upwards [hae] with ⟨θ, a⟩ hθ
  change ‖localEnergy θ Ω (occFam v occ θ) (F a)‖ ≤ Mbound
  rw [localEnergy_occFam_eq hΩ hvol hv occ θ (F a) (hF a) B (hFb a)]
  have hθ_icc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2⟩
  have h1 : ‖seaEnergy d θ * ∫ x, F a x * Ω.indicator 1 x‖ ≤
      max Msea 0 * (B * ∫ x, ‖Ω.indicator (1 : E d → ℝ) x‖) := by
    rw [norm_mul]
    exact mul_le_mul ((hMsea θ hθ_icc).trans (le_max_left _ _))
      (hsec_bdd hFm (fun a' x => (hFb a' x).1) hΩ_int a) (norm_nonneg _) (le_max_right _ _)
  have h2 : ‖∑ k : Fin N, (occ k).indicator (fun θ =>
        (∫ x, F a x * gradSq (v k) x) - θ * (∫ x, F a x * ‖v k x‖ ^ 2) +
          1 / 2 * ∑ i, ∫ x, pd i (F a) x * pd i (fun y => ‖v k y‖ ^ 2) x) θ‖ ≤
      ∑ k : Fin N, (B * (∫ x, ‖gradSq (v k) x‖) + B * (∫ x, ‖‖v k x‖ ^ 2‖) +
        1 / 2 * ∑ i, B * ∫ x, ‖pd i (fun y => ‖v k y‖ ^ 2) x‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases hk : θ ∈ occ k
    · simp only [Set.indicator_of_mem hk]
      have ha1 := hsec_bdd hFm (fun a' x => (hFb a' x).1) (hv_grad_int k) a
      have ha2 : ‖θ * ∫ x, F a x * ‖v k x‖ ^ 2‖ ≤ B * ∫ x, ‖‖v k x‖ ^ 2‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hθ.1.le]
        calc θ * ‖∫ x, F a x * ‖v k x‖ ^ 2‖
            ≤ 1 * (B * ∫ x, ‖‖v k x‖ ^ 2‖) :=
              mul_le_mul hθ.2 (hsec_bdd hFm (fun a' x => (hFb a' x).1) (hv_sq_int k) a)
                (norm_nonneg _) zero_le_one
          _ = B * ∫ x, ‖‖v k x‖ ^ 2‖ := one_mul _
      have ha3 : ‖1 / 2 * ∑ i, ∫ x, pd i (F a) x * pd i (fun y => ‖v k y‖ ^ 2) x‖ ≤
          1 / 2 * ∑ i, B * ∫ x, ‖pd i (fun y => ‖v k y‖ ^ 2) x‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          hsec_bdd (H := fun a x => pd i (F a) x) (hpd_m i) (hpd_b i) (hv_pdsq_int k i) a)
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ha1 ha2)) ha3)
    · simp only [Set.indicator_of_notMem hk, norm_zero]
      have hnn1 : 0 ≤ B * ∫ x, ‖gradSq (v k) x‖ :=
        mul_nonneg hB0 (integral_nonneg fun _ => norm_nonneg _)
      have hnn2 : 0 ≤ B * ∫ x, ‖‖v k x‖ ^ 2‖ :=
        mul_nonneg hB0 (integral_nonneg fun _ => norm_nonneg _)
      have hnn3 : 0 ≤ 1 / 2 * ∑ i, B * ∫ x, ‖pd i (fun y => ‖v k y‖ ^ 2) x‖ :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
          mul_nonneg hB0 (integral_nonneg fun _ => norm_nonneg _))
      linarith
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### The layer of a cube -/

private lemma measurableSet_lay {R w : ℝ} (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    MeasurableSet {q : (ℝ × E d) × E d |
      q.2 ∈ cubeAt (R • (p + q.1.2)) U (q.1.1 * R) \
        cubeAt (R • (p + q.1.2)) U (q.1.1 * R - 3 * w)} := by
  have hcube : ∀ c : ℝ, MeasurableSet {q : (ℝ × E d) × E d |
      q.2 ∈ cubeAt (R • (p + q.1.2)) U (q.1.1 * R - c)} := by
    intro c
    have heq : {q : (ℝ × E d) × E d | q.2 ∈ cubeAt (R • (p + q.1.2)) U (q.1.1 * R - c)} =
        ⋂ i : Fin d, {q : (ℝ × E d) × E d |
          |U.symm (q.2 - R • (p + q.1.2)) i| < q.1.1 * R - c} := by
      ext q; simp [cubeAt, cube]
    rw [heq]
    refine MeasurableSet.iInter fun i => (isOpen_lt ?_ ?_).measurableSet
    · have hc : Continuous fun q : (ℝ × E d) × E d =>
          U.symm (q.2 - R • (p + q.1.2)) :=
        U.symm.continuous.comp (by fun_prop)
      exact ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.comp hc).abs
    · exact ((continuous_fst.comp continuous_fst).mul continuous_const).sub continuous_const
  have h0 : MeasurableSet {q : (ℝ × E d) × E d | q.2 ∈ cubeAt (R • (p + q.1.2)) U (q.1.1 * R)} := by
    simpa using hcube 0
  exact h0.diff (hcube (3 * w))

private lemma measurableSet_lay_section {R w : ℝ} (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (x : E d) :
    MeasurableSet {a : ℝ × E d | x ∈ cubeAt (R • (p + a.2)) U (a.1 * R) \
        cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)} :=
  measurable_prodMk_right (measurableSet_lay (R := R) (w := w) p U)

private lemma measurable_lay_indicator {R w : ℝ} (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (x : E d) :
    Measurable fun a : ℝ × E d => (cubeAt (R • (p + a.2)) U (a.1 * R) \
        cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)).indicator (1 : E d → ℝ≥0∞) x := by
  have heq : (fun a : ℝ × E d => (cubeAt (R • (p + a.2)) U (a.1 * R) \
        cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)).indicator (1 : E d → ℝ≥0∞) x) =
      {a : ℝ × E d | x ∈ cubeAt (R • (p + a.2)) U (a.1 * R) \
        cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)}.indicator (1 : ℝ × E d → ℝ≥0∞) := by
    ext a
    classical
    simp only [Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]
  rw [heq]
  exact measurable_one.indicator (measurableSet_lay_section p U x)

private lemma lintegral_lay_indicator_le [NeZero d] {κ w r R : ℝ}
    (hκ : 0 < κ) (hw : 0 < w) (hr : 0 < r) (hR : 0 < R)
    (p : E d) (U : E d ≃ₗᵢ[ℝ] E d)
    (μ_y : Measure (E d)) [IsProbabilityMeasure μ_y] (x : E d) :
    let μ_r : Measure ℝ :=
      (ENNReal.ofReal (κ * r))⁻¹ • volume.restrict (Icc ((1 - 2 * κ) * r) ((1 - κ) * r))
    ∫⁻ a, (cubeAt (R • (p + a.2)) U (a.1 * R) \
        cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)).indicator (1 : E d → ℝ≥0∞) x ∂(μ_r.prod μ_y)
      ≤ ENNReal.ofReal (3 * w / (κ * r * R)) := by
  intro μ_r
  have hμr_fin : IsFiniteMeasure μ_r := by
    constructor
    simp only [μ_r, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (mul_pos hκ hr)))
      ENNReal.ofReal_lt_top
  have hmeas_a := measurable_lay_indicator (R := R) (w := w) p U x
  rw [lintegral_prod_symm _ hmeas_a.aemeasurable]
  calc ∫⁻ y, ∫⁻ r', (cubeAt (R • (p + y)) U (r' * R) \
          cubeAt (R • (p + y)) U (r' * R - 3 * w)).indicator (1 : E d → ℝ≥0∞) x ∂μ_r ∂μ_y
      ≤ ∫⁻ _y, ENNReal.ofReal (3 * w / (κ * r * R)) ∂μ_y := by
        refine lintegral_mono fun y => ?_
        have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, Finset.mem_univ _⟩
        let m : ℝ := Finset.univ.sup' hne fun i : Fin d => |U.symm (x - R • (p + y)) i|
        have hle : ∀ r' : ℝ,
            (cubeAt (R • (p + y)) U (r' * R) \
              cubeAt (R • (p + y)) U (r' * R - 3 * w)).indicator (1 : E d → ℝ≥0∞) x
            ≤ (Ioc (m / R) ((m + 3 * w) / R)).indicator (1 : ℝ → ℝ≥0∞) r' := by
          intro r'
          by_cases hx : x ∈ cubeAt (R • (p + y)) U (r' * R) \
              cubeAt (R • (p + y)) U (r' * R - 3 * w)
          · simp only [Set.indicator_of_mem hx, Pi.one_apply]
            have h1 : m < r' * R := (Finset.sup'_lt_iff hne).mpr fun i _ => hx.1 i
            have h2 : r' * R - 3 * w ≤ m := by
              have hnot := hx.2
              simp only [cubeAt, cube, mem_ofPred_eq] at hnot
              push Not at hnot
              obtain ⟨i, hi⟩ := hnot
              exact hi.trans (Finset.le_sup' (fun j => |U.symm (x - R • (p + y)) j|) (Finset.mem_univ i))
            have hmem : r' ∈ Ioc (m / R) ((m + 3 * w) / R) :=
              ⟨(div_lt_iff₀ hR).mpr h1, (le_div_iff₀ hR).mpr (by linarith)⟩
            simp [hmem]
          · rw [indicator_of_notMem hx]
            simp
        calc ∫⁻ r', (cubeAt (R • (p + y)) U (r' * R) \
                cubeAt (R • (p + y)) U (r' * R - 3 * w)).indicator (1 : E d → ℝ≥0∞) x ∂μ_r
            ≤ ∫⁻ r', (Ioc (m / R) ((m + 3 * w) / R)).indicator (1 : ℝ → ℝ≥0∞) r' ∂μ_r :=
              lintegral_mono hle
          _ = μ_r (Ioc (m / R) ((m + 3 * w) / R)) := lintegral_indicator_one measurableSet_Ioc
          _ ≤ (ENNReal.ofReal (κ * r))⁻¹ * volume (Ioc (m / R) ((m + 3 * w) / R)) := by
              simp only [μ_r, Measure.smul_apply, smul_eq_mul]
              exact enn_mul_left (Measure.restrict_le_self _) _
          _ = (ENNReal.ofReal (κ * r))⁻¹ * ENNReal.ofReal (3 * w / R) := by
              rw [Real.volume_Ioc]
              have : (m + 3 * w) / R - m / R = 3 * w / R := by ring
              rw [this]
          _ = ENNReal.ofReal (3 * w / (κ * r * R)) := by
              rw [← ENNReal.ofReal_inv_of_pos (mul_pos hκ hr),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
    _ = ENNReal.ofReal (3 * w / (κ * r * R)) := by
        rw [lintegral_const, measure_univ, mul_one]

private lemma lay_subset_dilate_cube {κ w r R r' : ℝ}
    (hκ : κ ∈ Ioc (0 : ℝ) (1 / 4)) (hw : 1 ≤ w) (hr : 0 < r) (hR : 0 < R)
    (hr' : r' ≤ (1 - κ) * r) {p y : E d} (hy : ‖y‖ ≤ κ ^ 2 * r / w)
    (U : E d ≃ₗᵢ[ℝ] E d) :
    cubeAt (R • (p + y)) U (r' * R) \ cubeAt (R • (p + y)) U (r' * R - 3 * w)
      ⊆ dilate R (cubeAt p U r) := by
  intro x hx i
  have hxi : |U.symm (x - R • (p + y)) i| < r' * R := hx.1 i
  have hsub : R⁻¹ • x - p = R⁻¹ • (x - R • (p + y)) + y := by
    rw [smul_sub, inv_smul_smul₀ hR.ne']
    abel
  have hlin : U.symm (R⁻¹ • x - p) i = R⁻¹ * U.symm (x - R • (p + y)) i + U.symm y i := by
    rw [hsub, map_add, map_smul]
    rfl
  have hyi : |U.symm y i| ≤ κ ^ 2 * r / w := by
    calc |U.symm y i| ≤ ‖U.symm y‖ := abs_apply_le_norm _ i
      _ = ‖y‖ := U.symm.norm_map y
      _ ≤ κ ^ 2 * r / w := hy
  have hε_lt : κ ^ 2 * r / w < κ * r := by
    have h1 : κ ^ 2 * r / w ≤ κ ^ 2 * r := div_le_self (by positivity) hw
    have h3 : 0 < κ * r * (1 - κ) := mul_pos (mul_pos hκ.1 hr) (by linarith [hκ.2])
    have h2 : κ ^ 2 * r < κ * r := by nlinarith
    linarith
  calc |U.symm (R⁻¹ • x - p) i|
      = |R⁻¹ * U.symm (x - R • (p + y)) i + U.symm y i| := by rw [hlin]
    _ ≤ |R⁻¹ * U.symm (x - R • (p + y)) i| + |U.symm y i| := abs_add_le _ _
    _ = R⁻¹ * |U.symm (x - R • (p + y)) i| + |U.symm y i| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hR)]
    _ < R⁻¹ * (r' * R) + κ * r := by
        have h1 : R⁻¹ * |U.symm (x - R • (p + y)) i| < R⁻¹ * (r' * R) :=
          mul_lt_mul_of_pos_left hxi (inv_pos.mpr hR)
        linarith
    _ = r' + κ * r := by field_simp
    _ ≤ r := by linarith

private lemma integral_volume_lay_inter_le [NeZero d] {κ w r R : ℝ}
    (hκ : 0 < κ) (hw : 0 < w) (hr : 0 < r) (hR : 0 < R)
    (p : E d) (U : E d ≃ₗᵢ[ℝ] E d)
    (μ_y : Measure (E d)) [IsProbabilityMeasure μ_y]
    {S : Set (E d)} (hS : MeasurableSet S) (hSvol : volume S ≠ ⊤) :
    let μ_r : Measure ℝ :=
      (ENNReal.ofReal (κ * r))⁻¹ • volume.restrict (Icc ((1 - 2 * κ) * r) ((1 - κ) * r))
    let Lay : ℝ × E d → Set (E d) := fun a =>
      cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)
    Integrable (fun a => volume.real (Lay a ∩ S)) (μ_r.prod μ_y) ∧
    ∫ a, volume.real (Lay a ∩ S) ∂(μ_r.prod μ_y) ≤ 3 * w / (κ * r * R) * volume.real S := by
  intro μ_r Lay
  have hμr_fin : IsFiniteMeasure μ_r := by
    constructor
    simp only [μ_r, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (mul_pos hκ hr)))
      ENNReal.ofReal_lt_top
  have hprod_set : MeasurableSet {q : (ℝ × E d) × E d | q.2 ∈ Lay q.1 ∧ q.2 ∈ S} :=
    (measurableSet_lay (R := R) (w := w) p U).inter (hS.preimage measurable_snd)
  have hmeas_ind : Measurable fun q : (ℝ × E d) × E d =>
      (Lay q.1).indicator (1 : E d → ℝ≥0∞) q.2 * S.indicator (1 : E d → ℝ≥0∞) q.2 := by
    have heq : (fun q : (ℝ × E d) × E d =>
          (Lay q.1).indicator (1 : E d → ℝ≥0∞) q.2 * S.indicator (1 : E d → ℝ≥0∞) q.2) =
        {q : (ℝ × E d) × E d | q.2 ∈ Lay q.1 ∧ q.2 ∈ S}.indicator (1 : (ℝ × E d) × E d → ℝ≥0∞) := by
      ext ⟨a, x⟩
      by_cases h1 : x ∈ Lay a <;> by_cases h2 : x ∈ S <;> simp [h1, h2]
    rw [heq]
    exact measurable_one.indicator hprod_set
  have hvol_eq : ∀ a : ℝ × E d,
      volume (Lay a ∩ S) =
      ∫⁻ x, (Lay a).indicator (1 : E d → ℝ≥0∞) x * S.indicator (1 : E d → ℝ≥0∞) x := by
    intro a
    have hLay_m : MeasurableSet (Lay a) := (isOpen_cubeAt _ _ _).measurableSet.diff
      (isOpen_cubeAt _ _ _).measurableSet
    rw [← lintegral_indicator_one (hLay_m.inter hS)]
    refine lintegral_congr fun x => ?_
    by_cases h1 : x ∈ Lay a <;> by_cases h2 : x ∈ S <;> simp [h1, h2]
  have hmeas_vol : Measurable fun a : ℝ × E d => volume.real (Lay a ∩ S) := by
    have hm : Measurable fun a : ℝ × E d => volume (Lay a ∩ S) := by
      simp_rw [hvol_eq]
      exact hmeas_ind.lintegral_prod_right'
    exact hm.ennreal_toReal
  have hint : Integrable (fun a => volume.real (Lay a ∩ S)) (μ_r.prod μ_y) := by
    refine Integrable.mono' (integrable_const (volume.real S)) hmeas_vol.aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_mono inter_subset_right hSvol
  refine ⟨hint, ?_⟩
  have hle_enn : ENNReal.ofReal (∫ a, volume.real (Lay a ∩ S) ∂(μ_r.prod μ_y))
      ≤ ENNReal.ofReal (3 * w / (κ * r * R) * volume.real S) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => measureReal_nonneg)]
    have hofReal : ∀ a, ENNReal.ofReal (volume.real (Lay a ∩ S)) = volume (Lay a ∩ S) := fun a =>
      ofReal_measureReal (ne_top_of_le_ne_top hSvol (measure_mono inter_subset_right))
    simp_rw [hofReal, hvol_eq]
    rw [← lintegral_prod _ hmeas_ind.aemeasurable, lintegral_prod_symm _ hmeas_ind.aemeasurable]
    calc ∫⁻ x, ∫⁻ a, (Lay a).indicator (1 : E d → ℝ≥0∞) x * S.indicator (1 : E d → ℝ≥0∞) x
            ∂(μ_r.prod μ_y)
        = ∫⁻ x, (∫⁻ a, (Lay a).indicator (1 : E d → ℝ≥0∞) x ∂(μ_r.prod μ_y)) *
            S.indicator (1 : E d → ℝ≥0∞) x := by
          refine lintegral_congr fun x => lintegral_mul_const _ ?_
          exact measurable_lay_indicator p U x
      _ ≤ ∫⁻ x, ENNReal.ofReal (3 * w / (κ * r * R)) * S.indicator (1 : E d → ℝ≥0∞) x := by
          refine lintegral_mono fun x => ?_
          exact enn_mul_right (lintegral_lay_indicator_le hκ hw hr hR p U μ_y x) _
      _ = ENNReal.ofReal (3 * w / (κ * r * R)) * volume S := by
          rw [lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS]
      _ = ENNReal.ofReal (3 * w / (κ * r * R) * volume.real S) := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal hSvol]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) measureReal_nonneg)).mp hle_enn

private lemma halfAt_dilate_eq [NeZero d] {R : ℝ} (hR : 0 < R) (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    halfAt (R • p) U = dilate R (halfAt p U) := by
  ext x
  simp only [halfAt, halfSpace, dilate, mem_ofPred_eq]
  have h1 : U.symm (R⁻¹ • x - p) 0 = R⁻¹ * U.symm (x - R • p) 0 := by
    have : R⁻¹ • x - p = R⁻¹ • (x - R • p) := by
      rw [smul_sub, inv_smul_smul₀ hR.ne']
    rw [this, map_smul]; rfl
  rw [h1]
  exact ⟨fun h => mul_neg_of_pos_of_neg (inv_pos.mpr hR) h,
    fun h => (mul_neg_iff.mp h).elim (fun h' => h'.2) (fun h' => absurd h'.1 (not_lt.mpr (inv_pos.mpr hR).le))⟩

private lemma dilate_inter_symmDiff_eq [NeZero d] {R : ℝ} (hR : 0 < R)
    (Ω : Set (E d)) (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    dilate R (cubeAt p U r) ∩ symmDiff Ω (halfAt (R • p) U) =
      dilate R (cubeAt p U r ∩ symmDiff (dilate R⁻¹ Ω) (halfAt p U)) := by
  rw [halfAt_dilate_eq hR p U]
  ext x
  have hΩ : x ∈ Ω ↔ R⁻¹ • x ∈ dilate R⁻¹ Ω := by
    simp [dilate, smul_inv_smul₀ hR.ne']
  simp only [mem_inter_iff, dilate, mem_ofPred_eq, Set.mem_symmDiff, hΩ]

private lemma halfAt_symmDiff_subset_slab [NeZero d] {R r ε₀ : ℝ} (hR : 0 < R)
    (p y : E d) (hy : ‖y‖ ≤ ε₀) (U : E d ≃ₗᵢ[ℝ] E d) :
    dilate R (cubeAt p U r) ∩ symmDiff (halfAt (R • p) U) (halfAt (R • (p + y)) U)
      ⊆ {x : E d | ∀ i : Fin d, |U.symm (x - R • p) i| ≤ if i = 0 then R * ε₀ else r * R} := by
  intro x ⟨hxc, hxs⟩ i
  have hx_i : |U.symm (x - R • p) i| < r * R := by
    have hi : |U.symm (R⁻¹ • x - p) i| < r := hxc i
    have hlin : U.symm (x - R • p) i = R * U.symm (R⁻¹ • x - p) i := by
      have : x - R • p = R • (R⁻¹ • x - p) := by
        rw [smul_sub, smul_inv_smul₀ hR.ne']
      rw [this, map_smul]; rfl
    rw [hlin, abs_mul, abs_of_pos hR]
    nlinarith
  by_cases hi0 : i = 0
  · subst hi0
    simp only [ite_true]
    let t0 := U.symm (x - R • p) 0
    let t1 := U.symm (x - R • (p + y)) 0
    have hdiff : |t0 - t1| ≤ R * ε₀ := by
      have heq : t0 - t1 = R * U.symm y 0 := by
        simp only [t0, t1]
        have hsub : (x - R • p) - (x - R • (p + y)) = R • y := by
          rw [smul_add]; abel
        have := congrArg (fun z : E d => U.symm z 0) hsub
        simpa [map_sub, map_smul] using this
      rw [heq, abs_mul, abs_of_pos hR]
      calc R * |U.symm y 0| ≤ R * ‖U.symm y‖ := mul_le_mul_of_nonneg_left (abs_apply_le_norm _ 0) hR.le
        _ = R * ‖y‖ := by rw [U.symm.norm_map]
        _ ≤ R * ε₀ := mul_le_mul_of_nonneg_left hy hR.le
    simp only [Set.mem_symmDiff, halfAt, halfSpace, mem_ofPred_eq] at hxs
    rcases hxs with ⟨ht0, ht1⟩ | ⟨ht1, ht0⟩
    · have ht1' : 0 ≤ t1 := not_lt.mp ht1
      rw [abs_le]
      have h1 := (abs_le.mp hdiff).1
      constructor <;> linarith
    · have ht0' : 0 ≤ t0 := not_lt.mp ht0
      rw [abs_le]
      have h2 := (abs_le.mp hdiff).2
      constructor <;> linarith
  · simp only [hi0, ite_false]
    exact hx_i.le

private lemma volume_slab_eq [NeZero d] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (c : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    volume {x : E d | ∀ i : Fin d, |U.symm (x - c) i| ≤ if i = 0 then a else b} =
      ENNReal.ofReal (2 * a * (2 * b) ^ (d - 1)) := by
  have hnn : ∀ i : Fin d, 0 ≤ if i = 0 then a else b := fun i => by
    split_ifs <;> assumption
  rw [volume_box_eq c U _ hnn]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin d))]
  simp only [ite_true]
  have hprod : ∏ i ∈ Finset.univ.erase (0 : Fin d), ENNReal.ofReal (2 * if i = 0 then a else b) =
      ENNReal.ofReal (2 * b) ^ (d - 1) := by
    calc ∏ i ∈ Finset.univ.erase (0 : Fin d), ENNReal.ofReal (2 * if i = 0 then a else b)
        = ∏ _i ∈ Finset.univ.erase (0 : Fin d), ENNReal.ofReal (2 * b) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
          simp [hne]
      _ = ENNReal.ofReal (2 * b) ^ (Finset.univ.erase (0 : Fin d)).card := Finset.prod_const _
      _ = ENNReal.ofReal (2 * b) ^ (d - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hprod, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]

/-! ### The mean of the cut-offs -/

private lemma cut_comp_continuous {α : Type*} [TopologicalSpace α] {w : ℝ} (hw_pos : 0 < w) {s : α → ℝ} {z : α → E d}
    (hs : Continuous s) (hz : Continuous z) : Continuous fun x => cut (s x) w (z x) := by
  have h := (cut_joint_continuous (d := d) hw_pos).comp (hs.prodMk hz)
  exact h

private lemma cut_sq_continuous {α : Type*} [TopologicalSpace α] {w : ℝ} (hw_pos : 0 < w) {s : α → ℝ} {z : α → E d}
    (hs : Continuous s) (hz : Continuous z) : Continuous fun x => cut (s x) w (z x) ^ 2 :=
  (cut_comp_continuous hw_pos hs hz).pow 2

private lemma cutF_continuous {w : ℝ} (hw_pos : 0 < w) (R : ℝ) (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    Continuous fun q : (ℝ × E d) × E d => cutAt (R • (p + q.1.2)) U (q.1.1 * R) w q.2 := by
  unfold cutAt
  exact cut_comp_continuous (s := fun q : (ℝ × E d) × E d => q.1.1 * R)
    (z := fun q : (ℝ × E d) × E d => U.symm (q.2 - R • (p + q.1.2))) hw_pos (by fun_prop)
    (U.symm.continuous.comp (by fun_prop))

private lemma cut_sq_le {w : ℝ} (hw_pos : 0 < w) (S : ℝ) (z : E d) : cut S w z ^ 2 ≤ 1 := by
  have h0 := (cut_props (d := d) (S := S) hw_pos).2.1 z
  have h1 := (cut_props (d := d) (S := S) hw_pos).2.2.1 z
  nlinarith

private lemma norm_cut_sq_le {w : ℝ} (hw_pos : 0 < w) (S : ℝ) (z : E d) : ‖cut S w z ^ 2‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact cut_sq_le hw_pos S z

/-- The mean of the squared cut-offs over the half side `r' R`. -/
private def meanCut (μ : Measure ℝ) (R w : ℝ) (U : E d ≃ₗᵢ[ℝ] E d) (u : E d) : ℝ :=
  ∫ r', cut (r' * R) w (R • U.symm u) ^ 2 ∂μ

private lemma meanCut_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) {w : ℝ} (hw_pos : 0 < w)
    (U : E d ≃ₗᵢ[ℝ] E d) : Continuous (meanCut μ R w U) := by
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (fun u => ?_)
    (fun u => ae_of_all _ fun r' => norm_cut_sq_le hw_pos _ _) (integrable_const 1) (ae_of_all _ fun r' => ?_)
  · exact (cut_sq_continuous (s := fun r' : ℝ => r' * R) (z := fun _ => R • U.symm u) hw_pos (by fun_prop)
      continuous_const).aestronglyMeasurable
  · exact cut_sq_continuous (s := fun _ : E d => r' * R) (z := fun u => R • U.symm u) hw_pos continuous_const
      (U.symm.continuous.const_smul R)

private lemma meanCut_nonneg (μ : Measure ℝ) (R w : ℝ) (U : E d ≃ₗᵢ[ℝ] E d) (u : E d) : 0 ≤ meanCut μ R w U u :=
  integral_nonneg fun _ => sq_nonneg _

private lemma meanCut_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) {w : ℝ} (hw_pos : 0 < w)
    (U : E d ≃ₗᵢ[ℝ] E d) (u : E d) : meanCut μ R w U u ≤ 1 := by
  have hc := cut_sq_continuous (s := fun r' : ℝ => r' * R) (z := fun _ => R • U.symm u) hw_pos (by fun_prop)
      continuous_const
  have h := integral_mono (μ := μ) (Integrable.mono' (integrable_const 1) hc.aestronglyMeasurable
    (ae_of_all _ fun r' => norm_cut_sq_le hw_pos _ _)) (integrable_const (1 : ℝ))
    (fun r' => cut_sq_le hw_pos (r' * R) (R • U.symm u))
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

private lemma meanCut_support {μ : Measure ℝ} {R w b : ℝ} (hw_pos : 0 < w) (hR_pos : 0 < R)
    (hae : ∀ᵐ r' ∂μ, r' ≤ b) (U : E d ≃ₗᵢ[ℝ] E d) (u : E d) (hu : u ∉ closedCubeAt 0 U b) :
    meanCut μ R w U u = 0 := by
  simp only [closedCubeAt, sub_zero, mem_ofPred_eq] at hu
  push Not at hu
  obtain ⟨i, hi⟩ := hu
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with r' hr'
  have hnot : R • U.symm u ∉ cube d (r' * R - w) := by
    intro hmem
    have hmi : |(R • U.symm u) i| < r' * R - w := hmem i
    have hcoord : |(R • U.symm u) i| = R * |U.symm u i| := by
      change |R * U.symm u i| = _
      rw [abs_mul, abs_of_pos hR_pos]
    rw [hcoord] at hmi
    have hle : r' * R ≤ b * R := mul_le_mul_of_nonneg_right hr' hR_pos.le
    have h3 : R * b < R * |U.symm u i| := mul_lt_mul_of_pos_left hi hR_pos
    linarith
  rw [(cut_props hw_pos).2.2.2.1 _ hnot]
  simp

private lemma meanCut_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R w b : ℝ} (hw_pos : 0 < w) (hR_pos : 0 < R)
    (hae : ∀ᵐ r' ∂μ, r' ≤ b) (hb : 0 ≤ b) (U : E d ≃ₗᵢ[ℝ] E d) :
    Integrable (meanCut μ R w U) ∧ ∫ u, |meanCut μ R w U u| ≤ (2 * b) ^ d := by
  have hsupp := meanCut_support hw_pos hR_pos hae U
  have hcs : HasCompactSupport (meanCut μ R w U) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedCubeAt 0 U b) fun u hu => ?_
    by_contra hnt
    exact hu (hsupp u hnt)
  have hint : Integrable (meanCut μ R w U) :=
    (meanCut_continuous μ R hw_pos U).integrable_of_hasCompactSupport hcs
  refine ⟨hint, ?_⟩
  have hm := (isClosed_closedCubeAt (0 : E d) U b).measurableSet
  have hvol := volume_closedCubeAt (0 : E d) U hb
  have hle : ∀ u, |meanCut μ R w U u| ≤ (closedCubeAt 0 U b).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    by_cases hu : u ∈ closedCubeAt 0 U b
    · rw [indicator_of_mem hu, abs_of_nonneg (meanCut_nonneg μ R w U u)]
      exact meanCut_le_one μ R hw_pos U u
    · rw [indicator_of_notMem hu, hsupp u hu, abs_zero]
  have hind : Integrable ((closedCubeAt (0 : E d) U b).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff hm).2 (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
  refine (integral_mono hint.abs hind hle).trans (le_of_eq ?_)
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one, measureReal_def, hvol,
    ENNReal.toReal_ofReal (by positivity)]

private lemma conv_props {K ζ f : E d → ℝ} {b ε ρ : ℝ} {U : E d ≃ₗᵢ[ℝ] E d} (hK_int : Integrable K)
    (hK_supp : ∀ u, u ∉ closedCubeAt 0 U b → K u = 0) (hζ_smooth : ContDiff ℝ ∞ ζ)
    (hζ_cs : HasCompactSupport ζ) (hζ_nn : ∀ y, 0 ≤ ζ y) (hζ_supp : ∀ y, ε ≤ ‖y‖ → ζ y = 0) (p : E d)
    (hρ : b + ε ≤ ρ) (hf_conv : ∀ x, f x = ∫ u, K u * ζ (x - p - u)) :
    (∀ x, x ∉ closedCubeAt p U ρ → f x = 0) ∧ ContDiff ℝ ∞ f ∧
    (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d)) ∧
    ∀ q : E d, ‖𝓕 (fun x => (f x : ℂ)) q‖ ≤ (∫ u, |K u|) * ‖𝓕 (fun y => (ζ y : ℂ)) q‖ := by
  have hζ_int : Integrable ζ volume := hζ_smooth.continuous.integrable_of_hasCompactSupport hζ_cs
  have hf_supp : ∀ x, x ∉ closedCubeAt p U ρ → f x = 0 := by
    intro x hx
    simp only [closedCubeAt, mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    rw [hf_conv x]
    have hzero : ∀ u, K u * ζ (x - p - u) = 0 := by
      intro u
      by_cases hu : u ∈ closedCubeAt 0 U b
      · have hui : |U.symm u i| ≤ b := by simpa [closedCubeAt] using hu i
        have htri : |U.symm (x - p) i| ≤ ‖x - p - u‖ + b := by
          have heq : U.symm (x - p) i = U.symm (x - p - u) i + U.symm u i := by
            have : x - p = (x - p - u) + u := by abel
            conv_lhs => rw [this]
            rw [map_add]; rfl
          calc |U.symm (x - p) i| ≤ |U.symm (x - p - u) i| + |U.symm u i| := by
                rw [heq]; exact abs_add_le _ _
            _ ≤ ‖U.symm (x - p - u)‖ + b := add_le_add (abs_apply_le_norm _ i) hui
            _ = ‖x - p - u‖ + b := by rw [U.symm.norm_map]
        have hnorm : ε ≤ ‖x - p - u‖ := by linarith
        rw [hζ_supp _ hnorm, mul_zero]
      · rw [hK_supp u hu, zero_mul]
    simp [hzero]
  have hf_smooth : ContDiff ℝ ∞ f := by
    have heq : f = fun x => ∫ u, K u * (fun z => ζ (z - p)) (x - u) := by
      ext x
      rw [hf_conv x]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      change K u * ζ (x - p - u) = K u * ζ (x - u - p)
      rw [sub_right_comm]
    rw [heq]
    have hζp_smooth : ContDiff ℝ ∞ (fun z => ζ (z - p)) :=
      hζ_smooth.comp (contDiff_id.sub contDiff_const)
    have hζp_cs : HasCompactSupport (fun z => ζ (z - p)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p ε) ?_
      intro z hz
      simp only [Function.mem_support, ne_eq] at hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hlt
      exact hz (hζ_supp (z - p) (le_of_not_ge hlt))
    exact contDiff_conv_smooth hK_int hζp_smooth hζp_cs
  have hf_tf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d)) := by
    refine ⟨Complex.ofRealCLM.contDiff.comp hf_smooth, ?_, subset_univ _⟩
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedCubeAt p U (ρ)) ?_
    intro x hx
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hx
    by_contra hnt
    exact hx (hf_supp x hnt)
  have hf_fourier : ∀ q : E d, ‖𝓕 (fun x => (f x : ℂ)) q‖ ≤
      (∫ u, |K u|) * ‖𝓕 (fun y => (ζ y : ℂ)) q‖ := by
    intro q
    have hfeq : (fun x => (f x : ℂ)) = fun x => ((∫ u, K u * ζ (x - p - u) : ℝ) : ℂ) := by
      ext x; rw [hf_conv x]
    rw [hfeq]
    exact fourier_conv_norm_le hK_int hζ_smooth.continuous hζ_int hζ_nn hζ_cs p q
  exact ⟨hf_supp, hf_smooth, hf_tf, hf_fourier⟩

private lemma mean_conv (μ : Measure ℝ) [IsProbabilityMeasure μ] {w : ℝ} (hw_pos : 0 < w) (R : ℝ) (p : E d)
    (U : E d ≃ₗᵢ[ℝ] E d) {ζ : E d → ℝ} (hζ_cont : Continuous ζ) (hζ_nn : ∀ y, 0 ≤ ζ y)
    [IsProbabilityMeasure (volume.withDensity fun y => ENNReal.ofReal (ζ y))] (x : E d) :
    ∫ a, cutAt (R • (p + a.2)) U (a.1 * R) w (R • x) ^ 2
      ∂(μ.prod (volume.withDensity fun y => ENNReal.ofReal (ζ y))) =
    ∫ u, meanCut μ R w U u * ζ (x - p - u) := by
  have hint : Integrable (fun a : ℝ × E d => cutAt (R • (p + a.2)) U (a.1 * R) w (R • x) ^ 2)
      (μ.prod (volume.withDensity fun y => ENNReal.ofReal (ζ y))) := by
    have hc : Continuous fun a : ℝ × E d => cutAt (R • (p + a.2)) U (a.1 * R) w (R • x) ^ 2 :=
      ((cutF_continuous hw_pos R p U).comp (continuous_id.prodMk continuous_const)).pow 2
    exact Integrable.mono' (integrable_const 1) hc.aestronglyMeasurable
      (ae_of_all _ fun a => norm_cut_sq_le hw_pos _ _)
  have h1 : ∀ y : E d, ∫ r', cutAt (R • (p + y)) U (r' * R) w (R • x) ^ 2 ∂μ = meanCut μ R w U (x - p - y) := by
    intro y
    have hsub : R • x - R • (p + y) = R • (x - p - y) := by rw [← smul_sub, sub_add_eq_sub_sub]
    simp only [meanCut, cutAt, hsub, map_smul]
  rw [integral_prod_symm _ hint]
  simp only [h1]
  rw [integral_withDensity_eq_integral_toReal_smul
      (hζ_cont.measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_sub_left_eq_self (fun u => meanCut μ R w U u * ζ (x - p - u)) volume (x - p)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h2 : x - p - (x - p - y) = y := by abel
  simp only [h2, ENNReal.toReal_ofReal (hζ_nn y), smul_eq_mul, mul_comm]

set_option maxHeartbeats 1000000 in
private lemma average_cut_props [NeZero d] {κ w r R : ℝ} (hκ : κ ∈ Ioc (0 : ℝ) (1 / 4)) (hw : 1 ≤ w)
    (hr_pos : 0 < r) (hR_pos : 0 < R) {ζ : E d → ℝ} (hζ_smooth : ContDiff ℝ ∞ ζ)
    (hζ_cs : HasCompactSupport ζ) (hζ_nn : ∀ y, 0 ≤ ζ y) (hζ_one : ∫ y, ζ y = 1)
    (hζ_supp : ∀ y, κ ^ 2 * r / w ≤ ‖y‖ → ζ y = 0) (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    ∃ (P : Measure (ℝ × E d)) (f : E d → ℝ), IsProbabilityMeasure P ∧
    (∀ᵐ a ∂P, a.1 ∈ Icc ((1 - 2 * κ) * r) ((1 - κ) * r) ∧ ‖a.2‖ ≤ κ ^ 2 * r / w) ∧
    (∀ x, ∫⁻ a, (cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)).indicator
      (1 : E d → ℝ≥0∞) x ∂P ≤ ENNReal.ofReal (3 * w / (κ * r * R))) ∧
    (∀ S : Set (E d), MeasurableSet S → volume S ≠ ⊤ →
      Integrable (fun a => volume.real ((cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)) ∩ S)) P ∧
      ∫ a, volume.real ((cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)) ∩ S) ∂P ≤
        3 * w / (κ * r * R) * volume.real S) ∧
    (∀ x, f (R⁻¹ • x) = ∫ a, cutAt (R • (p + a.2)) U (a.1 * R) w x ^ 2 ∂P) ∧
    (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
    (∀ x, x ∉ closedCubeAt p U ((1 - κ / 2) * r) → f x = 0) ∧ ContDiff ℝ ∞ f ∧
    (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d)) ∧
    ∀ q : E d, ‖𝓕 (fun x => (f x : ℂ)) q‖ ≤ (2 * r) ^ d * ‖𝓕 (fun y => (ζ y : ℂ)) q‖ := by
  have hw_pos : 0 < w := by linarith
  have hκ_pos : 0 < κ := hκ.1
  let ε₀ : ℝ := κ ^ 2 * r / w
  have hε₀_pos : 0 < ε₀ := by positivity
  have hζ_int : Integrable ζ volume := hζ_smooth.continuous.integrable_of_hasCompactSupport hζ_cs
  -- Probability measures μ_r, μ_y, P = μ_r.prod μ_y
  let a_r : ℝ := (1 - 2 * κ) * r
  let b_r : ℝ := (1 - κ) * r
  let μ_r : Measure ℝ := (ENNReal.ofReal (κ * r))⁻¹ • volume.restrict (Icc a_r b_r)
  haveI hμr_prob : IsProbabilityMeasure μ_r := by
    constructor
    simp only [μ_r, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    have hsub : b_r - a_r = κ * r := by simp [a_r, b_r]; ring
    rw [hsub, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mul_pos hκ_pos hr_pos)).ne'
      ENNReal.ofReal_ne_top]
  let μ_y : Measure (E d) := volume.withDensity fun y => ENNReal.ofReal (ζ y)
  haveI hμy_prob : IsProbabilityMeasure μ_y := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hζ_int (ae_of_all _ hζ_nn), hζ_one, ENNReal.ofReal_one]
  let P : Measure (ℝ × E d) := μ_r.prod μ_y
  have hμr_ae : ∀ᵐ r' ∂μ_r, r' ∈ Icc a_r b_r := by
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have hμy_ae : ∀ᵐ y ∂μ_y, ‖y‖ ≤ ε₀ := by
    refine (ae_withDensity_iff hζ_smooth.continuous.measurable.ennreal_ofReal).2 (ae_of_all _ fun y hy => ?_)
    by_contra hlt
    exact hy (by rw [hζ_supp y (not_le.1 hlt).le, ENNReal.ofReal_zero])
  have hP_ae : ∀ᵐ a ∂P, a.1 ∈ Icc a_r b_r ∧ ‖a.2‖ ≤ ε₀ :=
    (Measure.quasiMeasurePreserving_fst.ae hμr_ae).and
      (Measure.quasiMeasurePreserving_snd.ae hμy_ae)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let f : E d → ℝ := fun x => ∫ a, cutAt (R • (p + a.2)) U (a.1 * R) w (R • x) ^ 2 ∂P
  have hb : 0 ≤ b_r := mul_nonneg (by linarith [hκ.2]) hr_pos.le
  have hbr : b_r ≤ r := by
    have : 0 ≤ κ * r := by positivity
    simp only [b_r]; linarith
  have hae : ∀ᵐ r' ∂μ_r, r' ≤ b_r := hμr_ae.mono fun r' h => h.2
  obtain ⟨hK_int, hK_l1⟩ := meanCut_integrable (d := d) hw_pos hR_pos hae hb U
  have hρ : b_r + κ ^ 2 * r / w ≤ (1 - κ / 2) * r := by
    have h1 : κ ^ 2 * r / w ≤ κ ^ 2 * r := div_le_self (by positivity) hw
    have h2 : 0 ≤ κ * r * (1 / 4 - κ) := mul_nonneg (by positivity) (by linarith [hκ.2])
    have h3 : 0 ≤ κ * r := by positivity
    simp only [b_r]; nlinarith
  obtain ⟨hf_supp, hf_smooth, hf_tf, hf_fourier⟩ := conv_props (f := f) hK_int
    (meanCut_support hw_pos hR_pos hae U) hζ_smooth hζ_cs hζ_nn hζ_supp p hρ
    (fun x => mean_conv μ_r hw_pos R p U hζ_smooth.continuous hζ_nn x)
  have hf_int : ∀ x, Integrable (fun a : ℝ × E d => cutAt (R • (p + a.2)) U (a.1 * R) w (R • x) ^ 2) P := by
    intro x
    have hc : Continuous fun a : ℝ × E d => cutAt (R • (p + a.2)) U (a.1 * R) w (R • x) ^ 2 :=
      ((cutF_continuous hw_pos R p U).comp (continuous_id.prodMk continuous_const)).pow 2
    exact Integrable.mono' (integrable_const 1) hc.aestronglyMeasurable
      (ae_of_all _ fun a => norm_cut_sq_le hw_pos _ _)
  have hf_le_one : ∀ x, f x ≤ 1 := by
    intro x
    have h := integral_mono (hf_int x) (integrable_const (1 : ℝ)) (fun a => cut_sq_le hw_pos _ _)
    rw [integral_const, probReal_univ, one_smul] at h
    exact h
  refine ⟨P, f, hP_prob, hP_ae,
    fun x => lintegral_lay_indicator_le hκ_pos hw_pos hr_pos hR_pos p U μ_y x,
    fun S hS hSv => integral_volume_lay_inter_le hκ_pos hw_pos hr_pos hR_pos p U μ_y hS hSv,
    fun x => ?_, fun x => integral_nonneg fun _ => sq_nonneg _, hf_le_one, hf_supp, hf_smooth, hf_tf,
    fun q => (hf_fourier q).trans (mul_le_mul_of_nonneg_right (hK_l1.trans ?_) (norm_nonneg _))⟩
  · simp only [f, smul_inv_smul₀ hR_pos.ne']
  · exact pow_le_pow_left₀ (by positivity) (by linarith) d

/-! ### Steps (1) to (3): the localization -/

private lemma step_one_aux {μ : Measure ℝ} [SFinite μ] {D : ℝ → E d → ℝ}
    (hm : Measurable fun q : ℝ × E d => D q.1 q.2) (hnn : ∀ θ x, 0 ≤ D θ x) (hi : ∀ θ, Integrable (D θ))
    (hI : Integrable (fun θ => ∫ x, D θ x) μ) {g : E d → ℝ} (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x)
    (h1 : ∀ x, g x ≤ 1) :
    (∀ θ, Integrable (fun x => g x * D θ x)) ∧ Integrable (fun θ => ∫ x, g x * D θ x) μ := by
  have ha : ∀ θ, Integrable (fun x => g x * D θ x) := fun θ => by
    refine Integrable.mono' (hi θ) (hg.aestronglyMeasurable.mul (hi θ).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 x) (hnn θ x))]
    exact mul_le_of_le_one_left (hnn θ x) (h1 x)
  refine ⟨ha, Integrable.mono' hI ?_ (ae_of_all _ fun θ => ?_)⟩
  · have hs : StronglyMeasurable (fun q : ℝ × E d => g q.2 * D q.1 q.2) :=
      ((hg.comp measurable_snd).mul hm).stronglyMeasurable
    exact hs.integral_prod_right'.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => mul_nonneg (h0 x) (hnn θ x))]
    exact integral_mono (ha θ) (hi θ) fun x => mul_le_of_le_one_left (hnn θ x) (h1 x)

set_option maxHeartbeats 1000000 in
private lemma step_one {γ : ℝ} (hd1 : 1 ≤ d) (hγ : 1 ≤ γ) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hvol : volume Ω ≠ ⊤) {N : ℕ} {v : Fin N → E d → ℂ} {occ : Fin N → Set ℝ} (hv : IsBessel Ω v)
    (hocc : ∀ k, MeasurableSet (occ k))
    {f : E d → ℝ} (hf_smooth : ContDiff ℝ ∞ f) (hf_nn : ∀ x, 0 ≤ f x) (hf_le_one : ∀ x, f x ≤ 1)
    {p : E d} {U : E d ≃ₗᵢ[ℝ] E d} {ρ : ℝ} (hf_supp : ∀ x, x ∉ closedCubeAt p U ρ → f x = 0) (R : ℝ) :
    Integrable (fun θ => ∫ x, f (R⁻¹ • x) * locDens θ Ω (occFam v occ θ) x) (rieszMeasure γ) ∧
    ∫ θ, (∫ x, f (R⁻¹ • x) * locDens θ Ω (occFam v occ θ) x) ∂(rieszMeasure γ) ≤
      ∫ θ, (∫ x in dilate R (closedCubeAt p U ρ), locDens θ Ω (occFam v occ θ) x) ∂(rieszMeasure γ) := by
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  have hQ : MeasurableSet (dilate R (closedCubeAt p U ρ)) :=
    ((isClosed_closedCubeAt p U ρ).preimage (continuous_const_smul R⁻¹)).measurableSet
  have hD : ∀ θ x, 0 ≤ locDens θ Ω (occFam v occ θ) x := fun θ x =>
    locDens_nonneg hΩ.measurableSet hvol (isBessel_occFam hv occ θ) θ x
  have hli : ∀ θ, Integrable (locDens θ Ω (occFam v occ θ)) := fun θ =>
    (integral_locDens hd1 hΩ.measurableSet hvol (isBessel_occFam hv occ θ) θ).1
  have htot : Integrable (fun θ => ∫ x, locDens θ Ω (occFam v occ θ) x) (rieszMeasure γ) :=
    (integrable_locDens_prod hγ hd1 hΩ.measurableSet hvol hv hocc).1.integral_prod_left
  have hmeas := measurable_locDens hd1 hΩ.measurableSet hvol hv hocc
  have hA := step_one_aux (D := fun θ => locDens θ Ω (occFam v occ θ)) hmeas hD hli htot
    (g := fun x => f (R⁻¹ • x)) (hf_smooth.continuous.comp (continuous_const_smul R⁻¹)).measurable
    (fun x => hf_nn _) (fun x => hf_le_one _)
  have hB := step_one_aux (D := fun θ => locDens θ Ω (occFam v occ θ)) hmeas hD hli htot
    (g := (dilate R (closedCubeAt p U ρ)).indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hQ)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun x => indicator_le_self' (fun _ _ => zero_le_one) x)
  have he : ∀ θ, ∫ x in dilate R (closedCubeAt p U ρ), locDens θ Ω (occFam v occ θ) x =
      ∫ x, (dilate R (closedCubeAt p U ρ)).indicator (fun _ => (1 : ℝ)) x * locDens θ Ω (occFam v occ θ) x := by
    intro θ
    rw [← integral_indicator hQ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ dilate R (closedCubeAt p U ρ)
    · simp only [indicator_of_mem hx, one_mul]
    · simp only [indicator_of_notMem hx, zero_mul]
  refine ⟨hA.2, ?_⟩
  simp_rw [he]
  refine integral_mono hA.2 hB.2 fun θ => integral_mono (hA.1 θ) (hB.1 θ) fun x => ?_
  by_cases hx : x ∈ dilate R (closedCubeAt p U ρ)
  · simp only [indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (hf_le_one _) (hD θ x)
  · have hz : f (R⁻¹ • x) = 0 := hf_supp (R⁻¹ • x) hx
    simp only [indicator_of_notMem hx, hz]
    exact le_rfl

set_option maxHeartbeats 1000000 in
private lemma step_two {γ : ℝ} (hγ : 1 ≤ γ) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hvol : volume Ω ≠ ⊤) {N : ℕ} {v : Fin N → E d → ℂ} {occ : Fin N → Set ℝ} (hv : IsBessel Ω v)
    (hocc : ∀ k, MeasurableSet (occ k))
    (he_le : ∀ k, (occ k).Nonempty → energy (v k) ≤ mass (v k))
    {X : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (F : X → E d → ℝ)
    (hF_smooth : ∀ a, ContDiff ℝ 1 (F a)) (B_F : ℝ)
    (hF_bound : ∀ a x, |F a x| ≤ B_F ∧ ‖fderiv ℝ (F a) x‖ ≤ B_F)
    (hF_meas : Measurable fun q : X × E d => F q.1 q.2) {f : E d → ℝ} {R : ℝ} (hR2 : 2 ≤ R)
    (hf_inv_eq : ∀ x, f (R⁻¹ • x) = ∫ a, F a x ∂P)
    (hstep1_lhs_int : Integrable
      (fun θ => ∫ x, f (R⁻¹ • x) * locDens θ Ω (occFam v occ θ) x) (rieszMeasure γ))
    (hf_tf : (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d))) {A C_ls C_sz C₀' : ℝ}
    (hA_nn : 0 ≤ A) (hCls : 0 < C_ls) (hCsz : 0 < C_sz)
    (hf_fourier : ∀ q : E d, ‖𝓕 (fun x => (f x : ℂ)) q‖ ≤ A * (1 + ‖q‖) ^ (-((d : ℝ) + 5)))
    (hlocal_scaled : ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set (E d), MeasurableSet Ω →
      volume Ω ≠ ⊤ → ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G → ∀ (f : E d → ℝ) (A : ℝ),
      (fun x => (f x : ℂ)) ∈ testFunctions (univ : Set (E d)) →
      (∀ q, ‖𝓕 (fun x => (f x : ℂ)) q‖ ≤ A * (1 + ‖q‖) ^ (-((d : ℝ) + 5))) → ∀ R : ℝ, 2 ≤ R →
      |(∫ x, f (R⁻¹ • x) * locDens θ Ω G x) - localEnergy θ Ω G (fun x => f (R⁻¹ • x))|
        ≤ C_ls * A * size Ω G * (R ^ (-(2 : ℝ)) * Real.log R))
    (hsize_le : ∀ Ω : Set (E d), MeasurableSet Ω → volume Ω ≠ ⊤ →
      ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G → (∀ l, energy (G l) ≤ mass (G l)) →
      size Ω G ≤ C_sz * volume.real Ω)
    (hvol_le' : volume.real Ω ≤ C₀' * R ^ d) :
    (∫ a, (∫ θ, localEnergy θ Ω (occFam v occ θ) (F a) ∂(rieszMeasure γ)) ∂P)
        - γ * C_ls * A * C_sz * C₀' * R ^ d * (R ^ (-(2 : ℝ)) * Real.log R) ≤
      ∫ θ, (∫ x, f (R⁻¹ • x) * locDens θ Ω (occFam v occ θ) x) ∂(rieszMeasure γ) := by
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  have hR_pos : 0 < R := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hprod_le : Integrable (Function.uncurry fun θ a =>
      localEnergy θ Ω (occFam v occ θ) (F a)) ((rieszMeasure γ).prod P) :=
    integrable_localEnergy_occFam_prod hγ hΩ.measurableSet hvol hv hocc P F hF_smooth B_F
      hF_bound hF_meas
  have hle_int_θ : Integrable (fun θ =>
      localEnergy θ Ω (occFam v occ θ) (fun x => f (R⁻¹ • x))) (rieszMeasure γ) := by
    have heq : (fun θ => localEnergy θ Ω (occFam v occ θ) (fun x => f (R⁻¹ • x))) =
        fun θ => ∫ a, localEnergy θ Ω (occFam v occ θ) (F a) ∂P := by
      ext θ
      simp_rw [hf_inv_eq]
      exact localEnergy_average hΩ.measurableSet hvol (isBessel_occFam hv occ θ) θ P F
        hF_smooth B_F hF_bound hF_meas
    rw [heq]
    exact hprod_le.integral_prod_left
  have hswap : ∫ θ, localEnergy θ Ω (occFam v occ θ) (fun x => f (R⁻¹ • x)) ∂(rieszMeasure γ) =
      ∫ a, (∫ θ, localEnergy θ Ω (occFam v occ θ) (F a) ∂(rieszMeasure γ)) ∂P := by
    have heq : (fun θ => localEnergy θ Ω (occFam v occ θ) (fun x => f (R⁻¹ • x))) =
        fun θ => ∫ a, localEnergy θ Ω (occFam v occ θ) (F a) ∂P := by
      ext θ
      simp_rw [hf_inv_eq]
      exact localEnergy_average hΩ.measurableSet hvol (isBessel_occFam hv occ θ) θ P F
        hF_smooth B_F hF_bound hF_meas
    rw [heq]
    exact integral_integral_swap hprod_le
  rw [← hswap]
  have hconst_int : ∫ _θ, (C_ls * A * C_sz * C₀' * R ^ d * (R ^ (-(2 : ℝ)) * Real.log R))
      ∂(rieszMeasure γ) =
      γ * C_ls * A * C_sz * C₀' * R ^ d * (R ^ (-(2 : ℝ)) * Real.log R) := by
    rw [integral_const, smul_eq_mul, Measure.real, rieszMeasure_univ hγ,
      ENNReal.toReal_ofReal hγ_pos.le]
    ring
  rw [← hconst_int, ← integral_sub hle_int_θ (integrable_const _)]
  refine integral_mono_ae (hle_int_θ.sub (integrable_const _)) hstep1_lhs_int ?_
  filter_upwards [rieszMeasure_ae γ] with θ hθ
  have hls := hlocal_scaled θ hθ Ω hΩ.measurableSet hvol (Fin N) (occFam v occ θ)
    (isBessel_occFam hv occ θ) f A hf_tf hf_fourier R hR2
  have hsz : size Ω (occFam v occ θ) ≤ C_sz * volume.real Ω := by
    refine hsize_le Ω hΩ.measurableSet hvol (Fin N) (occFam v occ θ) (isBessel_occFam hv occ θ) ?_
    intro k
    by_cases hk : θ ∈ occ k
    · simp only [occFam, Set.indicator_of_mem hk]
      exact he_le k ⟨θ, hk⟩
    · simp only [occFam, Set.indicator_of_notMem hk]
      have h0 : (0 : E d → ℂ) = fun _ => 0 := rfl
      simp [energy, mass, gradSq, pd, h0]
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have herr_le : C_ls * A * size Ω (occFam v occ θ) * (R ^ (-(2 : ℝ)) * Real.log R) ≤
      C_ls * A * C_sz * C₀' * R ^ d * (R ^ (-(2 : ℝ)) * Real.log R) := by
    have h1 : size Ω (occFam v occ θ) ≤ C_sz * (C₀' * R ^ d) :=
      hsz.trans (mul_le_mul_of_nonneg_left hvol_le' hCsz.le)
    have h2 : C_ls * A * size Ω (occFam v occ θ) ≤ C_ls * A * C_sz * C₀' * R ^ d := by
      calc C_ls * A * size Ω (occFam v occ θ)
          ≤ C_ls * A * (C_sz * (C₀' * R ^ d)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C_ls * A * C_sz * C₀' * R ^ d := by ring
    exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.rpow_nonneg hR_pos.le _) hlogR_nn)
  have habs := (abs_le.mp hls).1
  linarith

/-! ### Step (6): the gradient term -/

private lemma gradSq_measurable {X : Type*} [MeasurableSpace X] (F : X → E d → ℝ) (hF : ∀ a, ContDiff ℝ 1 (F a))
    (hFm : Measurable fun q : X × E d => F q.1 q.2) : Measurable fun q : X × E d => gradSq (F q.1) q.2 := by
  unfold gradSq
  exact measurable_finset_sum_aux Finset.univ fun i _ => ((measurable_pd_joint F hF hFm i).norm).pow_const 2

private lemma gradCut_measurable {w : ℝ} (hw_pos : 0 < w) (R : ℝ) (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    Measurable fun q : (ℝ × E d) × E d =>
      gradSq (cutAt (R • (p + q.1.2)) U (q.1.1 * R) w) q.2 := by
  have h := gradSq_measurable (fun (a : ℝ × E d) (x : E d) => cutAt (R • (p + a.2)) U (a.1 * R) w x)
    (fun a => (contDiff_cutAt hw_pos).of_le (by simp)) (cutF_continuous hw_pos R p U).measurable
  exact h

/-- The integrals `∫ G_a D_θ` are jointly integrable. -/
private lemma weight_prod_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {X : Type} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {G : X → E d → ℝ} (hGm : Measurable fun q : X × E d => G q.1 q.2)
    (hG0 : ∀ a x, 0 ≤ G a x) {M : ℝ} (hGM : ∀ a x, G a x ≤ M) {D : ℝ → E d → ℝ}
    (hDm : Measurable fun q : ℝ × E d => D q.1 q.2) (hD0 : ∀ θ x, 0 ≤ D θ x) {T : E d → ℝ} (hT : Integrable T)
    (hDT : ∀ θ x, D θ x ≤ T x) :
    (∀ θ a, Integrable (fun x => G a x * D θ x)) ∧
    Integrable (Function.uncurry fun θ a => ∫ x, G a x * D θ x) (μ.prod P) := by
  have hle : ∀ θ a x, ‖G a x * D θ x‖ ≤ M * T x := fun θ a x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 a x) (hD0 θ x))]
    exact mul_le_mul (hGM a x) (hDT θ x) (hD0 θ x) ((hG0 a x).trans (hGM a x))
  refine ⟨fun θ a => ?_, ?_⟩
  · refine Integrable.mono' (hT.const_mul M) ?_ (ae_of_all _ fun x => hle θ a x)
    exact ((hGm.comp measurable_prodMk_left).mul (hDm.comp measurable_prodMk_left)).aestronglyMeasurable
  · have hs : StronglyMeasurable (fun q : (ℝ × X) × E d => G q.1.2 q.2 * D q.1.1 q.2) :=
      ((hGm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hDm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    refine Integrable.mono' (integrable_const (∫ x, M * T x)) hs.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    exact norm_integral_le_of_norm_le (hT.const_mul M) (ae_of_all _ fun x => hle q.1 q.2 x)

/-- If `G_a` lives on `L_a ∩ Q` and `x` is in `L_a` with probability at most `c`, then the mean of `∫ G_a D` is at
most `M c ∫_Q D`. -/
private lemma layer_mean {X : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] {G : X → E d → ℝ}
    (hG0 : ∀ a x, 0 ≤ G a x) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) {D : E d → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (hDm : Measurable D) (hDi : Integrable D) (hint : ∀ a, Integrable (fun x => G a x * D x))
    (hint2 : Integrable (fun a => ∫ x, G a x * D x) P) {L : X → Set (E d)}
    (hL : MeasurableSet {q : X × E d | q.2 ∈ L q.1})
    (hLc : ∀ x, ∫⁻ a, (L a).indicator (1 : E d → ℝ≥0∞) x ∂P ≤ ENNReal.ofReal c) {Q : Set (E d)}
    (hQ : MeasurableSet Q) (hGL : ∀ᵐ a ∂P, ∀ x, (x ∈ L a ∧ x ∈ Q ∧ G a x ≤ M) ∨ G a x = 0) :
    ∫ a, (∫ x, G a x * D x) ∂P ≤ M * c * ∫ x in Q, D x := by
  have hLm : ∀ x, Measurable fun a => (L a).indicator (1 : E d → ℝ≥0∞) x := fun x => by
    have h : (fun a => (L a).indicator (1 : E d → ℝ≥0∞) x) = {a | x ∈ L a}.indicator (1 : X → ℝ≥0∞) := by
      ext a
      classical
      simp only [Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]
    rw [h]
    exact measurable_one.indicator (measurable_prodMk_right hL)
  have hLm2 : Measurable fun q : X × E d => (L q.1).indicator (1 : E d → ℝ≥0∞) q.2 := by
    have h : (fun q : X × E d => (L q.1).indicator (1 : E d → ℝ≥0∞) q.2) =
        {q : X × E d | q.2 ∈ L q.1}.indicator (1 : X × E d → ℝ≥0∞) := by
      ext q
      classical
      simp only [Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]
    rw [h]
    exact measurable_one.indicator hL
  let V : E d → ℝ≥0∞ := Q.indicator (fun x => ENNReal.ofReal (D x))
  have hV : Measurable V := hDm.ennreal_ofReal.indicator hQ
  have hle : ∫⁻ a, (∫⁻ x, ENNReal.ofReal (G a x * D x)) ∂P ≤
      ∫⁻ a, (∫⁻ x, ENNReal.ofReal M * ((L a).indicator (1 : E d → ℝ≥0∞) x * V x)) ∂P := by
    refine lintegral_mono_ae (hGL.mono fun a ha => lintegral_mono fun x => ?_)
    rcases ha x with ⟨h1, h2, h3⟩ | h
    · simp only [V, indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, one_mul]
      rw [← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h3 (hD0 x))
    · simp [h]
  have hsw : ∫⁻ a, (∫⁻ x, ENNReal.ofReal M * ((L a).indicator (1 : E d → ℝ≥0∞) x * V x)) ∂P =
      ∫⁻ x, (∫⁻ a, ENNReal.ofReal M * ((L a).indicator (1 : E d → ℝ≥0∞) x * V x) ∂P) :=
    lintegral_lintegral_swap (measurable_const.mul (hLm2.mul (hV.comp measurable_snd))).aemeasurable
  have h3 : ∫⁻ x, (∫⁻ a, ENNReal.ofReal M * ((L a).indicator (1 : E d → ℝ≥0∞) x * V x) ∂P) ≤
      ENNReal.ofReal (M * c) * ∫⁻ x, V x := by
    rw [← lintegral_const_mul _ hV]
    refine lintegral_mono fun x => ?_
    rw [lintegral_const_mul _ ((hLm x).mul_const _), lintegral_mul_const _ (hLm x), ENNReal.ofReal_mul hM,
      mul_assoc]
    exact enn_mul_left (enn_mul_right (hLc x) _) _
  have hVi : ∫⁻ x, V x = ENNReal.ofReal (∫ x in Q, D x) := by
    rw [lintegral_indicator hQ, ofReal_integral_eq_lintegral_ofReal hDi.integrableOn (ae_of_all _ hD0)]
  have h4 : ENNReal.ofReal (∫ a, (∫ x, G a x * D x) ∂P) ≤ ENNReal.ofReal (M * c * ∫ x in Q, D x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint2
      (ae_of_all _ fun a => integral_nonneg fun x => mul_nonneg (hG0 a x) (hD0 x))]
    have h5 : ∀ a, ENNReal.ofReal (∫ x, G a x * D x) = ∫⁻ x, ENNReal.ofReal (G a x * D x) := fun a =>
      ofReal_integral_eq_lintegral_ofReal (hint a) (ae_of_all _ fun x => mul_nonneg (hG0 a x) (hD0 x))
    simp only [h5]
    refine (hle.trans (hsw.le.trans h3)).trans_eq ?_
    rw [hVi, ← ENNReal.ofReal_mul (mul_nonneg hM hc)]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hM hc) (setIntegral_nonneg hQ fun x _ => hD0 x))).1 h4

/-- Integration over `θ` of a bound for the means. -/
private lemma mean_theta {μ : Measure ℝ} [IsFiniteMeasure μ] {X : Type} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {H : ℝ → X → ℝ} (hH : Integrable (Function.uncurry H) (μ.prod P)) {B q : ℝ}
    {e : ℝ → ℝ} (he : Integrable e μ) (hb : ∀ᵐ θ ∂μ, ∫ a, H θ a ∂P ≤ B * (q + e θ)) :
    ∫ a, (∫ θ, H θ a ∂μ) ∂P ≤ B * (μ.real univ * q + ∫ θ, e θ ∂μ) := by
  rw [← integral_integral_swap hH]
  have h1 : Integrable (fun θ => B * (q + e θ)) μ := ((integrable_const q).add he).const_mul B
  refine (integral_mono_ae hH.integral_prod_left h1 hb).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (integrable_const q) he, integral_const, smul_eq_mul]

private lemma dens_occFam_measurable {Ω : Set (E d)} {N : ℕ} {v : Fin N → E d → ℂ} {occ : Fin N → Set ℝ}
    (hv : IsBessel Ω v) (hocc : ∀ k, MeasurableSet (occ k)) :
    Measurable fun q : ℝ × E d => dens (occFam v occ q.1) q.2 := by
  have h : (fun q : ℝ × E d => dens (occFam v occ q.1) q.2) =
      fun q => ∑ k : Fin N, (occ k ×ˢ (univ : Set (E d))).indicator (fun q : ℝ × E d => ‖v k q.2‖ ^ 2) q := by
    ext ⟨θ, x⟩
    rw [dens_occFam]
    refine Finset.sum_congr rfl fun k _ => ?_
    classical
    simp only [Set.indicator_apply, mem_prod, mem_univ, and_true]
  rw [h]
  refine measurable_finset_sum_aux Finset.univ fun k _ => Measurable.indicator ?_ ((hocc k).prod MeasurableSet.univ)
  exact (contDiff_norm_sq (hv.mem k).1).continuous.measurable.comp measurable_snd

private lemma dens_occFam_le {N : ℕ} (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ) (θ : ℝ) (x : E d) :
    dens (occFam v occ θ) x ≤ dens v x := by
  rw [dens_occFam]
  exact Finset.sum_le_sum fun k _ => indicator_le_self' (fun _ _ => sq_nonneg _) θ

private lemma dens_nonneg' {ι : Type} [Fintype ι] (G : ι → E d → ℂ) (x : E d) : 0 ≤ dens G x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma gradCut_bounds {w C_g : ℝ} (hw_pos : 0 < w)
    (hcut_grad : ∀ S w : ℝ, 0 < w → ∀ x : E d, gradSq (cut S w) x ≤ C_g / w ^ 2 ∧
      (x ∈ cube d (S - 2 * w) → gradSq (cut S w) x = 0) ∧ (x ∉ cube d (S - w) → gradSq (cut S w) x = 0))
    (c : E d) (U : E d ≃ₗᵢ[ℝ] E d) (S : ℝ) (x : E d) :
    0 ≤ gradSq (cutAt c U S w) x ∧ gradSq (cutAt c U S w) x ≤ C_g / w ^ 2 ∧
    (x ∈ cubeAt c U S \ cubeAt c U (S - 3 * w) ∨ gradSq (cutAt c U S w) x = 0) := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_, ?_⟩
  · rw [cutAt_gradSq_eq hw_pos]
    exact (hcut_grad S w hw_pos _).1
  · rw [cutAt_gradSq_eq hw_pos]
    have h := hcut_grad S w hw_pos (U.symm (x - c))
    by_cases h1 : x ∈ cubeAt c U S
    · by_cases h2 : x ∈ cubeAt c U (S - 3 * w)
      · refine Or.inr (h.2.1 fun i => ?_)
        have hi : |U.symm (x - c) i| < S - 3 * w := h2 i
        linarith
      · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr (h.2.2 fun hmem => h1 fun i => ?_)
      have hi : |U.symm (x - c) i| < S - w := hmem i
      linarith

private lemma volume_dilate_cubeAt {r R : ℝ} (hr_pos : 0 < r) (hR_pos : 0 < R) (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    MeasurableSet (dilate R (cubeAt p U r)) ∧ volume (dilate R (cubeAt p U r)) ≠ ⊤ ∧
    volume.real (dilate R (cubeAt p U r)) ≤ (2 * r * R) ^ d := by
  have h1 : volume (dilate R (cubeAt p U r)) ≤ ENNReal.ofReal ((2 * r * R) ^ d) := by
    rw [volume_dilate hR_pos]
    refine (enn_mul_left (volume_cubeAt_le p U hr_pos.le) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨(isOpen_dilate hR_pos (isOpen_cubeAt p U r)).measurableSet,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

private lemma grad_prod_integrable {γ : ℝ} (hγ : 1 ≤ γ) {Ω : Set (E d)} {N : ℕ} {v : Fin N → E d → ℂ} {occ : Fin N → Set ℝ} (hv : IsBessel Ω v)
    (hocc : ∀ k, MeasurableSet (occ k))
    (P : Measure (ℝ × E d)) [IsProbabilityMeasure P] {w C_g : ℝ} (hw_pos : 0 < w)
    (hcut_grad : ∀ S w : ℝ, 0 < w → ∀ x : E d, gradSq (cut S w) x ≤ C_g / w ^ 2 ∧
      (x ∈ cube d (S - 2 * w) → gradSq (cut S w) x = 0) ∧ (x ∉ cube d (S - w) → gradSq (cut S w) x = 0))
    (R : ℝ) (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    (∀ θ, ∀ a : ℝ × E d, Integrable (fun x => gradSq (cutAt (R • (p + a.2)) U (a.1 * R) w) x *
      dens (occFam v occ θ) x)) ∧
    Integrable (Function.uncurry fun θ (a : ℝ × E d) =>
      ∫ x, gradSq (cutAt (R • (p + a.2)) U (a.1 * R) w) x * dens (occFam v occ θ) x)
      ((rieszMeasure γ).prod P) := by
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  exact weight_prod_integrable (μ := rieszMeasure γ) P
    (G := fun (a : ℝ × E d) x => gradSq (cutAt (R • (p + a.2)) U (a.1 * R) w) x) (gradCut_measurable hw_pos R p U)
    (fun a x => (gradCut_bounds hw_pos hcut_grad (R • (p + a.2)) U (a.1 * R) x).1)
    (fun a x => (gradCut_bounds hw_pos hcut_grad (R • (p + a.2)) U (a.1 * R) x).2.1)
    (D := fun θ => dens (occFam v occ θ)) (dens_occFam_measurable hv hocc) (fun θ x => dens_nonneg' _ x)
    (integrable_dens hv) (fun θ x => dens_occFam_le v occ θ x)

private lemma step_six [NeZero d] {γ : ℝ} (hγ : 1 ≤ γ) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hvol : volume Ω ≠ ⊤) {N : ℕ} {v : Fin N → E d → ℂ} {occ : Fin N → Set ℝ} (hv : IsBessel Ω v)
    (hocc : ∀ k, MeasurableSet (occ k))
    (P : Measure (ℝ × E d)) [IsProbabilityMeasure P] {κ w r R C_g C_dm C₀' : ℝ}
    (hκ : κ ∈ Ioc (0 : ℝ) (1 / 4)) (hw : 1 ≤ w) (hr_pos : 0 < r) (hR_pos : 0 < R)
    (hCg : 0 < C_g) (hCdm : 0 < C_dm)
    (hcut_grad : ∀ S w : ℝ, 0 < w → ∀ x : E d, gradSq (cut S w) x ≤ C_g / w ^ 2 ∧
      (x ∈ cube d (S - 2 * w) → gradSq (cut S w) x = 0) ∧ (x ∉ cube d (S - w) → gradSq (cut S w) x = 0))
    (p : E d) (U : E d ≃ₗᵢ[ℝ] E d)
    (hP_ae : ∀ᵐ a ∂P, a.1 ∈ Icc ((1 - 2 * κ) * r) ((1 - κ) * r) ∧ ‖a.2‖ ≤ κ ^ 2 * r / w)
    (hlay : ∀ x, ∫⁻ a, (cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)).indicator
      (1 : E d → ℝ≥0∞) x ∂P ≤ ENNReal.ofReal (3 * w / (κ * r * R)))
    (hdens_mass : ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set (E d), MeasurableSet Ω →
      volume Ω ≠ ⊤ → ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G → ∀ A : Set (E d), MeasurableSet A →
      volume A ≠ ⊤ → ∫ x in A, dens G x ≤ C_dm * (volume.real A + famExcess θ Ω G))
    (hfam_int : Integrable (fun θ => famExcess θ Ω (occFam v occ θ)) (rieszMeasure γ))
    (hexcess' : ∫ θ, famExcess θ Ω (occFam v occ θ) ∂(rieszMeasure γ) ≤ C₀' * R ^ (d - 1)) :
    ∫ a, (∫ θ, (∫ x, gradSq (cutAt (R • (p + a.2)) U (a.1 * R) w) x *
      dens (occFam v occ θ) x) ∂(rieszMeasure γ)) ∂P ≤
      3 * C_g * C_dm / (w * κ * r * R) * (γ * (2 * r * R) ^ d + C₀' * R ^ (d - 1)) := by
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  have hw_pos : 0 < w := by linarith
  have hκ_pos : 0 < κ := hκ.1
  have hγ_pos : 0 < γ := by linarith
  obtain ⟨hint, hprod⟩ := grad_prod_integrable hγ hv hocc P hw_pos hcut_grad R p U
  obtain ⟨hQm, hQt, hQv⟩ := volume_dilate_cubeAt hr_pos hR_pos p U
  have hbd : ∀ᵐ θ ∂(rieszMeasure γ), ∫ a, (∫ x, gradSq (cutAt (R • (p + a.2)) U (a.1 * R) w) x *
      dens (occFam v occ θ) x) ∂P ≤ 3 * C_g * C_dm / (w * κ * r * R) *
        ((2 * r * R) ^ d + famExcess θ Ω (occFam v occ θ)) := by
    filter_upwards [rieszMeasure_ae γ, hprod.prod_right_ae] with θ hθ hθi
    have hBθ := isBessel_occFam hv occ θ
    have h1 := layer_mean P (G := fun (a : ℝ × E d) x => gradSq (cutAt (R • (p + a.2)) U (a.1 * R) w) x)
      (fun a x => (gradCut_bounds hw_pos hcut_grad (R • (p + a.2)) U (a.1 * R) x).1)
      (M := C_g / w ^ 2) (c := 3 * w / (κ * r * R)) (by positivity) (by positivity)
      (D := dens (occFam v occ θ)) (fun x => dens_nonneg' _ x) (contDiff_dens hBθ).continuous.measurable
      (integrable_dens hBθ) (fun a => hint θ a) hθi (measurableSet_lay (R := R) (w := w) p U) hlay hQm
      (hP_ae.mono fun a ha x => by
        have hb := gradCut_bounds hw_pos hcut_grad (R • (p + a.2)) U (a.1 * R) x
        rcases hb.2.2 with h | h
        · exact Or.inl ⟨h, lay_subset_dilate_cube hκ hw hr_pos hR_pos ha.1.2 ha.2 U h, hb.2.1⟩
        · exact Or.inr h)
    have h2 := hdens_mass θ hθ Ω hΩ.measurableSet hvol (Fin N) (occFam v occ θ) hBθ _ hQm hQt
    have hM : C_g / w ^ 2 * (3 * w / (κ * r * R)) = 3 * C_g / (w * κ * r * R) := by field_simp
    rw [hM] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
    have h3 : 3 * C_g / (w * κ * r * R) *
        (C_dm * (volume.real (dilate R (cubeAt p U r)) + famExcess θ Ω (occFam v occ θ))) =
        3 * C_g * C_dm / (w * κ * r * R) *
          (volume.real (dilate R (cubeAt p U r)) + famExcess θ Ω (occFam v occ θ)) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (mean_theta P hprod hfam_int hbd).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [measureReal_def, rieszMeasure_univ hγ, ENNReal.toReal_ofReal hγ_pos.le]
  linarith

/-! ### Step (7): the half space term -/

set_option maxHeartbeats 1000000 in
private lemma step_seven [NeZero d] (hd : 2 ≤ d) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (P : Measure (ℝ × E d)) [IsProbabilityMeasure P] {κ w r R : ℝ}
    (hκ : κ ∈ Ioc (0 : ℝ) (1 / 4)) (hw : 1 ≤ w) (hr_pos : 0 < r) (hR_pos : 0 < R)
    (p : E d) (U : E d ≃ₗᵢ[ℝ] E d)
    (hP_ae : ∀ᵐ a ∂P, a.1 ∈ Icc ((1 - 2 * κ) * r) ((1 - κ) * r) ∧ ‖a.2‖ ≤ κ ^ 2 * r / w)
    (hlayS : ∀ S : Set (E d), MeasurableSet S → volume S ≠ ⊤ →
      Integrable (fun a => volume.real ((cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)) ∩ S)) P ∧
      ∫ a, volume.real ((cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)) ∩ S) ∂P ≤
        3 * w / (κ * r * R) * volume.real S) :
    Integrable (fun a => volume.real ((cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)) ∩
      symmDiff Ω (halfAt (R • (p + a.2)) U))) P ∧
    ∫ a, volume.real ((cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)) ∩
        symmDiff Ω (halfAt (R • (p + a.2)) U)) ∂P ≤
      3 * w / (κ * r * R) * R ^ d *
        volume.real (cubeAt p U r ∩ symmDiff (dilate R⁻¹ Ω) (halfAt p U)) +
      3 * 2 ^ d * κ * r ^ (d - 1) * R ^ (d - 1) := by
  have hw_pos : 0 < w := by linarith
  have hκ_pos : 0 < κ := hκ.1
  let ε₀ : ℝ := κ ^ 2 * r / w
  have hε₀_pos : 0 < ε₀ := by positivity
  let Lay : ℝ × E d → Set (E d) := fun a =>
    cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)
  let Q_in : Set (E d) := dilate R (cubeAt p U r)
  have hQ_in_meas : MeasurableSet Q_in := (isOpen_dilate hR_pos (isOpen_cubeAt p U r)).measurableSet
  have hQ_in_vol_le : volume Q_in ≤ ENNReal.ofReal ((2 * r * R) ^ d) := by
    rw [volume_dilate hR_pos]
    calc ENNReal.ofReal (R ^ d) * volume (cubeAt p U r)
        ≤ ENNReal.ofReal (R ^ d) * ENNReal.ofReal ((2 * r) ^ d) :=
          enn_mul_left (volume_cubeAt_le p U hr_pos.le) _
      _ = ENNReal.ofReal ((2 * r * R) ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hQ_in_vol_ne_top : volume Q_in ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ_in_vol_le
  have hQ_in_vol_real : volume.real Q_in ≤ (2 * r * R) ^ d := by
    calc volume.real Q_in ≤ (ENNReal.ofReal ((2 * r * R) ^ d)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ_in_vol_le
      _ = (2 * r * R) ^ d := ENNReal.toReal_ofReal (by positivity)
  -- Step (7): half-space term
  let S₁ : Set (E d) := Q_in ∩ symmDiff Ω (halfAt (R • p) U)
  let S₂ : Set (E d) := {x : E d | ∀ i : Fin d,
    |U.symm (x - R • p) i| ≤ if i = 0 then R * ε₀ else r * R}
  have hS₁_meas : MeasurableSet S₁ :=
    hQ_in_meas.inter (hΩ.measurableSet.symmDiff
      (isOpen_lt ((EuclideanSpace.proj 0 : E d →L[ℝ] ℝ).continuous.comp
        (U.symm.continuous.comp (continuous_id.sub continuous_const))) continuous_const).measurableSet)
  have hS₁_ne_top : volume S₁ ≠ ⊤ :=
    ne_top_of_le_ne_top hQ_in_vol_ne_top (measure_mono inter_subset_left)
  have hS₂_meas : MeasurableSet S₂ := by
    have heq : S₂ = ⋂ i : Fin d, {x : E d |
        |U.symm (x - R • p) i| ≤ if i = 0 then R * ε₀ else r * R} := by ext x; simp [S₂]
    rw [heq]
    exact MeasurableSet.iInter fun i => (isClosed_le
      (((EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.comp
        (U.symm.continuous.comp (continuous_id.sub continuous_const))).abs)
      continuous_const).measurableSet
  have hS₂_vol : volume S₂ = ENNReal.ofReal (2 * (R * ε₀) * (2 * (r * R)) ^ (d - 1)) :=
    volume_slab_eq (by positivity) (by positivity) (R • p) U
  have hS₂_ne_top : volume S₂ ≠ ⊤ := by rw [hS₂_vol]; exact ENNReal.ofReal_ne_top
  obtain ⟨hS₁_int, hS₁_le⟩ :=
    hlayS S₁ hS₁_meas hS₁_ne_top
  obtain ⟨hS₂_int, hS₂_le⟩ :=
    hlayS S₂ hS₂_meas hS₂_ne_top
  have hhalf_meas : Measurable fun a : ℝ × E d =>
      volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) := by
    have hset : MeasurableSet {q : (ℝ × E d) × E d |
        q.2 ∈ Lay q.1 ∧ q.2 ∈ symmDiff Ω (halfAt (R • (p + q.1.2)) U)} := by
      have hhalf_m : MeasurableSet {q : (ℝ × E d) × E d | q.2 ∈ halfAt (R • (p + q.1.2)) U} := by
        have hc : Continuous fun q : (ℝ × E d) × E d => U.symm (q.2 - R • (p + q.1.2)) 0 :=
          (EuclideanSpace.proj 0 : E d →L[ℝ] ℝ).continuous.comp
            (U.symm.continuous.comp (by fun_prop))
        exact (isOpen_lt hc continuous_const).measurableSet
      exact (measurableSet_lay p U).inter ((hΩ.measurableSet.preimage measurable_snd).symmDiff hhalf_m)
    have hm : Measurable fun a : ℝ × E d =>
        volume (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) := measurable_measure_prodMk_left hset
    exact hm.ennreal_toReal
  have hhalf_ae_le : ∀ᵐ a ∂P,
      volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) ≤
      volume.real (Lay a ∩ S₁) + volume.real (Lay a ∩ S₂) := by
    filter_upwards [hP_ae] with a ha
    have hsub : Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U) ⊆ (Lay a ∩ S₁) ∪ (Lay a ∩ S₂) := by
      intro x ⟨hxl, hxs⟩
      have hxQ : x ∈ Q_in := lay_subset_dilate_cube hκ hw hr_pos hR_pos ha.1.2 ha.2 U hxl
      have htri : x ∈ symmDiff Ω (halfAt (R • p) U) ∨
          x ∈ symmDiff (halfAt (R • p) U) (halfAt (R • (p + a.2)) U) := by
        simp only [Set.mem_symmDiff] at hxs ⊢
        by_cases h0 : x ∈ halfAt (R • p) U <;> tauto
      rcases htri with h1 | h2
      · exact Or.inl ⟨hxl, hxQ, h1⟩
      · exact Or.inr ⟨hxl, halfAt_symmDiff_subset_slab hR_pos p a.2 ha.2 U ⟨hxQ, h2⟩⟩
    have hfin1 : volume (Lay a ∩ S₁) ≠ ⊤ := ne_top_of_le_ne_top hS₁_ne_top (measure_mono inter_subset_right)
    have hfin2 : volume (Lay a ∩ S₂) ≠ ⊤ := ne_top_of_le_ne_top hS₂_ne_top (measure_mono inter_subset_right)
    calc volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U))
        ≤ volume.real ((Lay a ∩ S₁) ∪ (Lay a ∩ S₂)) :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
            (measure_union_le _ _)) (measure_mono hsub)
      _ ≤ (volume (Lay a ∩ S₁) + volume (Lay a ∩ S₂)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (measure_union_le _ _)
      _ = volume.real (Lay a ∩ S₁) + volume.real (Lay a ∩ S₂) := ENNReal.toReal_add hfin1 hfin2
  have hhalf_int : Integrable (fun a =>
      volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U))) P := by
    refine Integrable.mono' (hS₁_int.add hS₂_int) hhalf_meas.aestronglyMeasurable ?_
    filter_upwards [hhalf_ae_le] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact ha
  have hstep7 : ∫ a, volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) ∂P ≤
      3 * w / (κ * r * R) * R ^ d *
        volume.real (cubeAt p U r ∩ symmDiff (dilate R⁻¹ Ω) (halfAt p U)) +
      3 * 2 ^ d * κ * r ^ (d - 1) * R ^ (d - 1) := by
    have hS₁_vol : volume.real S₁ =
        R ^ d * volume.real (cubeAt p U r ∩ symmDiff (dilate R⁻¹ Ω) (halfAt p U)) := by
      simp only [S₁, Q_in, dilate_inter_symmDiff_eq hR_pos, Measure.real, volume_dilate hR_pos,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ R ^ d)]
    have hS₂_vol_real : volume.real S₂ = 2 * (R * ε₀) * (2 * (r * R)) ^ (d - 1) := by
      simp [Measure.real, hS₂_vol, ENNReal.toReal_ofReal (by positivity :
        0 ≤ 2 * (R * ε₀) * (2 * (r * R)) ^ (d - 1))]
    have hS₂_simp : 3 * w / (κ * r * R) * volume.real S₂ =
        3 * 2 ^ d * κ * r ^ (d - 1) * R ^ (d - 1) := by
      rw [hS₂_vol_real]
      have hpow2 : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        ring
      simp only [ε₀]
      rw [mul_pow, mul_pow, hpow2]
      field_simp
    calc ∫ a, volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) ∂P
        ≤ ∫ a, (volume.real (Lay a ∩ S₁) + volume.real (Lay a ∩ S₂)) ∂P :=
          integral_mono_ae hhalf_int (hS₁_int.add hS₂_int) hhalf_ae_le
      _ = (∫ a, volume.real (Lay a ∩ S₁) ∂P) + (∫ a, volume.real (Lay a ∩ S₂) ∂P) :=
          integral_add hS₁_int hS₂_int
      _ ≤ 3 * w / (κ * r * R) * volume.real S₁ + 3 * w / (κ * r * R) * volume.real S₂ :=
          add_le_add hS₁_le hS₂_le
      _ = _ := by rw [hS₁_vol, hS₂_simp]; ring
  exact ⟨hhalf_int, hstep7⟩

/-! ### Step (4): the cubes -/

set_option maxHeartbeats 1000000 in
private lemma step_four [NeZero d] {γ : ℝ} (hγ : 1 ≤ γ) (hsc : 0 ≤ surfaceConst γ d) {Ω : Set (E d)}
    {N : ℕ} {v : Fin N → E d → ℂ} {occ : Fin N → Set ℝ}
    (P : Measure (ℝ × E d)) [IsProbabilityMeasure P] {κ w r R C_cg : ℝ}
    (hκ : κ ∈ Ioc (0 : ℝ) (1 / 4)) (hw : 1 ≤ w) (hr_pos : 0 < r) (hR_pos : 0 < R) (hR16 : 16 * w / r ≤ R)
    (hCcg : 0 < C_cg) (p : E d) (U : E d ≃ₗᵢ[ℝ] E d)
    (hP_ae : ∀ᵐ a ∂P, a.1 ∈ Icc ((1 - 2 * κ) * r) ((1 - κ) * r) ∧ ‖a.2‖ ≤ κ ^ 2 * r / w)
    (hcube : ∀ (p' : E d) (S : ℝ), 8 * w ≤ S → surfaceConst γ d * (2 * S) ^ (d - 1) ≤
      (∫ θ, (localEnergy θ Ω (occFam v occ θ) (fun x => cutAt p' U S w x ^ 2)
        + ∫ x, gradSq (cutAt p' U S w) x * dens (occFam v occ θ) x) ∂(rieszMeasure γ))
      + C_cg * (S ^ (d - 1) / w
        + volume.real ((cubeAt p' U S \ cubeAt p' U (S - 3 * w)) ∩ symmDiff Ω (halfAt p' U)) + w * S ^ (d - 2)))
    (hprod_le : Integrable (Function.uncurry fun θ a => localEnergy θ Ω (occFam v occ θ)
      (fun x => cutAt (R • (p + a.2)) U (a.1 * R) w x ^ 2)) ((rieszMeasure γ).prod P))
    (hgrad_prod_int : Integrable (Function.uncurry fun θ a =>
      ∫ x, gradSq (cutAt (R • (p + a.2)) U (a.1 * R) w) x * dens (occFam v occ θ) x)
      ((rieszMeasure γ).prod P))
    (hhalf_int : Integrable (fun a => volume.real ((cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)) ∩
      symmDiff Ω (halfAt (R • (p + a.2)) U))) P) :
    surfaceConst γ d * (2 * (1 - 2 * κ) * r) ^ (d - 1) * R ^ (d - 1) ≤
      (∫ a, (∫ θ, localEnergy θ Ω (occFam v occ θ)
        (fun x => cutAt (R • (p + a.2)) U (a.1 * R) w x ^ 2) ∂(rieszMeasure γ)) ∂P) +
      (∫ a, (∫ θ, (∫ x, gradSq (cutAt (R • (p + a.2)) U (a.1 * R) w) x *
        dens (occFam v occ θ) x) ∂(rieszMeasure γ)) ∂P) +
      C_cg * ((r * R) ^ (d - 1) / w +
        (∫ a, volume.real ((cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)) ∩
          symmDiff Ω (halfAt (R • (p + a.2)) U)) ∂P) +
        w * (r * R) ^ (d - 2)) := by
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  have hw_pos : 0 < w := by linarith
  have hκ_pos : 0 < κ := hκ.1
  let a_r : ℝ := (1 - 2 * κ) * r
  let b_r : ℝ := (1 - κ) * r
  let F : ℝ × E d → E d → ℝ := fun a x => cutAt (R • (p + a.2)) U (a.1 * R) w x ^ 2
  let Lay : ℝ × E d → Set (E d) := fun a =>
    cubeAt (R • (p + a.2)) U (a.1 * R) \ cubeAt (R • (p + a.2)) U (a.1 * R - 3 * w)
  let gradTerm : ℝ × E d → ℝ := fun a =>
    ∫ θ, (∫ x, gradSq (cutAt (R • (p + a.2)) U (a.1 * R) w) x *
      dens (occFam v occ θ) x) ∂(rieszMeasure γ)
  have hgradTerm_int : Integrable gradTerm P := hgrad_prod_int.integral_prod_right
  have hstep4 :
      surfaceConst γ d * (2 * (1 - 2 * κ) * r) ^ (d - 1) * R ^ (d - 1) ≤
      (∫ a, (∫ θ, localEnergy θ Ω (occFam v occ θ) (F a) ∂(rieszMeasure γ)) ∂P) +
      (∫ a, gradTerm a ∂P) +
      C_cg * ((r * R) ^ (d - 1) / w +
        (∫ a, volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) ∂P) +
        w * (r * R) ^ (d - 2)) := by
    have h_ae : ∀ᵐ a ∂P,
        surfaceConst γ d * (2 * (1 - 2 * κ) * r) ^ (d - 1) * R ^ (d - 1) ≤
        (∫ θ, localEnergy θ Ω (occFam v occ θ) (F a) ∂(rieszMeasure γ)) +
        gradTerm a +
        C_cg * ((r * R) ^ (d - 1) / w +
          volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) +
          w * (r * R) ^ (d - 2)) := by
      filter_upwards [hP_ae, hprod_le.prod_left_ae, hgrad_prod_int.prod_left_ae] with a ha h1 h2
      have h8w : 8 * w ≤ a.1 * R := by
        have har : r / 2 ≤ a.1 := by
          have : r / 2 ≤ a_r := by simp [a_r]; nlinarith [hκ.2, hr_pos]
          linarith [ha.1.1]
        have h16 : 16 * w ≤ r * R := by
          have := (div_le_iff₀ hr_pos).mp hR16
          linarith
        nlinarith
      have hcg := hcube (R • (p + a.2)) (a.1 * R) h8w
      have hsplit :
          ∫ θ, (localEnergy θ Ω (occFam v occ θ) (F a) +
            ∫ x, gradSq (cutAt (R • (p + a.2)) U (a.1 * R) w) x *
              dens (occFam v occ θ) x) ∂(rieszMeasure γ) =
          (∫ θ, localEnergy θ Ω (occFam v occ θ) (F a) ∂(rieszMeasure γ)) + gradTerm a := by
        exact integral_add h1 h2
      rw [hsplit] at hcg
      have hmain : surfaceConst γ d * (2 * (1 - 2 * κ) * r) ^ (d - 1) * R ^ (d - 1) ≤
          surfaceConst γ d * (2 * (a.1 * R)) ^ (d - 1) := by
        rw [mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ hsc
        have h12 : 0 ≤ 1 - 2 * κ := by linarith [hκ.2]
        refine pow_le_pow_left₀ (by positivity) ?_ (d - 1)
        have := mul_le_mul_of_nonneg_right ha.1.1 hR_pos.le
        linarith
      have har_le : a.1 * R ≤ r * R := by
        have : a.1 ≤ b_r := ha.1.2
        have hbr_le : b_r ≤ r := by simp [b_r]; nlinarith [hκ_pos, hr_pos]
        nlinarith
      have ha_nn : 0 ≤ a.1 * R := by
        have : 0 ≤ a_r := by simp [a_r]; nlinarith [hκ.2, hr_pos]
        nlinarith [ha.1.1]
      have herr1 : (a.1 * R) ^ (d - 1) / w ≤ (r * R) ^ (d - 1) / w :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ ha_nn har_le (d - 1)) hw_pos.le
      have herr2 : w * (a.1 * R) ^ (d - 2) ≤ w * (r * R) ^ (d - 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn har_le (d - 2)) hw_pos.le
      calc surfaceConst γ d * (2 * (1 - 2 * κ) * r) ^ (d - 1) * R ^ (d - 1)
          ≤ surfaceConst γ d * (2 * (a.1 * R)) ^ (d - 1) := hmain
        _ ≤ _ := hcg
        _ ≤ _ := by
            have h5 : C_cg * ((a.1 * R) ^ (d - 1) / w +
                volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) + w * (a.1 * R) ^ (d - 2)) ≤
                C_cg * ((r * R) ^ (d - 1) / w +
                volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) + w * (r * R) ^ (d - 2)) :=
              mul_le_mul_of_nonneg_left (by linarith) hCcg.le
            exact add_le_add le_rfl h5
    have hI : Integrable (fun a => ∫ θ, localEnergy θ Ω (occFam v occ θ) (F a) ∂(rieszMeasure γ)) P :=
      hprod_le.integral_prod_right
    have hV : Integrable (fun a => volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U))) P := hhalf_int
    have e1 : Integrable (fun a => (∫ θ, localEnergy θ Ω (occFam v occ θ) (F a) ∂(rieszMeasure γ)) +
        gradTerm a) P := hI.add hgradTerm_int
    have e2 : Integrable (fun a => (r * R) ^ (d - 1) / w +
          volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U))) P := (integrable_const _).add hV
    have e3 : Integrable (fun a => (r * R) ^ (d - 1) / w +
          volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) + w * (r * R) ^ (d - 2)) P :=
      e2.add (integrable_const _)
    have e4 : Integrable (fun a => C_cg * ((r * R) ^ (d - 1) / w +
          volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) + w * (r * R) ^ (d - 2))) P :=
      e3.const_mul C_cg
    have hrhs_int : Integrable (fun a =>
        (∫ θ, localEnergy θ Ω (occFam v occ θ) (F a) ∂(rieszMeasure γ)) + gradTerm a +
        C_cg * ((r * R) ^ (d - 1) / w +
          volume.real (Lay a ∩ symmDiff Ω (halfAt (R • (p + a.2)) U)) +
          w * (r * R) ^ (d - 2))) P :=
      e1.add e4
    have hint_le := integral_mono_ae (integrable_const _) hrhs_int h_ae
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul, integral_add e1 e4,
        integral_add hI hgradTerm_int, integral_const_mul, integral_add e2 (integrable_const _),
        integral_add (integrable_const _) hV, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
        probReal_univ, one_mul, one_mul] at hint_le
    exact hint_le
  exact hstep4

/-! ### The last arithmetic -/

set_option maxHeartbeats 1000000 in
private lemma final_arith (hd : 2 ≤ d) {γ κ w r R C_ls C_sz C_cg C_g C_dm A C₀' s V I C₁ C₂ : ℝ}
    (hγ_pos : 0 < γ) (hκ : κ ∈ Ioc (0 : ℝ) (1 / 4)) (hw_pos : 0 < w) (hr_pos : 0 < r) (hR2 : 2 ≤ R)
    (hCls : 0 < C_ls) (hCsz : 0 < C_sz) (hCcg : 0 < C_cg) (hCg : 0 < C_g) (hCdm : 0 < C_dm)
    (hA_nn : 0 ≤ A) (hC₀'_nn : 0 ≤ C₀') (hV : 0 ≤ V)
    (hC₁ : C₁ = (3 * C_g * C_dm * γ * 2 ^ d + C_cg) + 3 * 2 ^ d * C_cg + 3 * C_cg)
    (hC₂_err : γ * C_ls * A * C_sz * C₀' + 3 * C_g * C_dm * C₀' / (w * κ * r) * (Real.log 2)⁻¹ +
      C_cg * w * r ^ (d - 2) * (Real.log 2)⁻¹ ≤ C₂)
    (hcomb :
      s * (2 * (1 - 2 * κ) * r) ^ (d - 1) * R ^ (d - 1)
        - 3 * C_g * C_dm / (w * κ * r * R) * (γ * (2 * r * R) ^ d + C₀' * R ^ (d - 1))
        - C_cg * ((r * R) ^ (d - 1) / w +
            (3 * w / (κ * r * R) * R ^ d *
              V +
              3 * 2 ^ d * κ * r ^ (d - 1) * R ^ (d - 1)) +
            w * (r * R) ^ (d - 2))
        - γ * C_ls * A * C_sz * C₀' * R ^ d * (R ^ (-(2 : ℝ)) * Real.log R)
      ≤ I) :
    s * (2 * (1 - 2 * κ) * r) ^ (d - 1) - C₁ * (1 / (w * κ) + κ) * r ^ (d - 1)
      - C₁ * w / (κ * r) * V - C₂ * (Real.log R / R) ≤ (R ^ (d - 1))⁻¹ * I := by
  have hκ_pos : 0 < κ := hκ.1
  have hR_pos : 0 < R := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hRd1_pos : 0 < R ^ (d - 1) := pow_pos hR_pos (d - 1)
  have hinv_le := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hRd1_pos.le)
  have hRd_eq : R ^ d = R ^ (d - 1) * R := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hRd1_eq : R ^ (d - 1) = R ^ (d - 2) * R := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
  have hinv_R_le : R⁻¹ ≤ (Real.log 2)⁻¹ * (Real.log R / R) := by
    have hlog : Real.log 2 ≤ Real.log R := Real.log_le_log two_pos hR2
    have hdiv : Real.log 2 / R ≤ Real.log R / R := div_le_div_of_nonneg_right hlog hR_pos.le
    calc R⁻¹ = (Real.log 2)⁻¹ * (Real.log 2 / R) := by field_simp
      _ ≤ (Real.log 2)⁻¹ * (Real.log R / R) := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hlog2.le)
  have hterm_log : (R ^ (d - 1))⁻¹ * (R ^ d * (R ^ (-(2 : ℝ)) * Real.log R)) = Real.log R / R := by
    have hrpow : R ^ (-(2 : ℝ)) = (R ^ 2)⁻¹ := by
      rw [Real.rpow_neg hR_pos.le]
      norm_cast
    rw [hRd_eq, hrpow]
    field_simp
  have hterm_grad :
      (R ^ (d - 1))⁻¹ * (3 * C_g * C_dm / (w * κ * r * R) *
        (γ * (2 * r * R) ^ d + C₀' * R ^ (d - 1))) =
      (3 * C_g * C_dm * γ * 2 ^ d) * (1 / (w * κ)) * r ^ (d - 1) +
        (3 * C_g * C_dm * C₀' / (w * κ * r)) * R⁻¹ := by
    have hr_eq : r ^ d = r ^ (d - 1) * r := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [mul_pow, mul_pow, hr_eq, hRd_eq]
    field_simp
  have hterm_cg1 : (R ^ (d - 1))⁻¹ * (C_cg * ((r * R) ^ (d - 1) / w)) ≤
      C_cg * (1 / (w * κ)) * r ^ (d - 1) := by
    have heq : (R ^ (d - 1))⁻¹ * (C_cg * ((r * R) ^ (d - 1) / w)) = C_cg * (1 / w) * r ^ (d - 1) := by
      rw [mul_pow]; field_simp
    rw [heq]
    have hκ1 : 1 / w ≤ 1 / (w * κ) := by
      rw [div_le_div_iff₀ hw_pos (mul_pos hw_pos hκ_pos)]
      nlinarith [hκ.2, hw_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ1 hCcg.le) (by positivity)
  have hterm_cg_half :
      (R ^ (d - 1))⁻¹ * (C_cg * (3 * w / (κ * r * R) * R ^ d *
        V)) =
      (3 * C_cg) * w / (κ * r) *
        V := by
    rw [hRd_eq]
    field_simp
  have hterm_cg_slab :
      (R ^ (d - 1))⁻¹ * (C_cg * (3 * 2 ^ d * κ * r ^ (d - 1) * R ^ (d - 1))) =
      (3 * 2 ^ d * C_cg) * κ * r ^ (d - 1) := by
    field_simp
  have hterm_cg_w :
      (R ^ (d - 1))⁻¹ * (C_cg * (w * (r * R) ^ (d - 2))) =
      (C_cg * w * r ^ (d - 2)) * R⁻¹ := by
    rw [mul_pow, hRd1_eq]
    field_simp
  have hmain_eq : (R ^ (d - 1))⁻¹ *
      (s * (2 * (1 - 2 * κ) * r) ^ (d - 1) * R ^ (d - 1)) =
      s * (2 * (1 - 2 * κ) * r) ^ (d - 1) := by
    field_simp
  have hC₁_bound1 :
      (3 * C_g * C_dm * γ * 2 ^ d + C_cg) * (1 / (w * κ)) * r ^ (d - 1) +
        (3 * 2 ^ d * C_cg) * κ * r ^ (d - 1) ≤
      C₁ * (1 / (w * κ) + κ) * r ^ (d - 1) := by
    have h1 : 3 * C_g * C_dm * γ * 2 ^ d + C_cg ≤ C₁ := by
      rw [hC₁]; linarith [show 0 ≤ 3 * 2 ^ d * C_cg + 3 * C_cg by positivity]
    have h2 : 3 * 2 ^ d * C_cg ≤ C₁ := by
      rw [hC₁]
      linarith [show 0 ≤ 3 * C_g * C_dm * γ * 2 ^ d + C_cg + 3 * C_cg by positivity]
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 / (w * κ)))
      (by positivity : 0 ≤ r ^ (d - 1))
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hκ_pos.le)
      (by positivity : 0 ≤ r ^ (d - 1))
    linarith
  have hC₁_bound2 :
      (3 * C_cg) * w / (κ * r) *
        V ≤
      C₁ * w / (κ * r) *
        V := by
    have h3 : 3 * C_cg ≤ C₁ := by
      rw [hC₁]
      linarith [show 0 ≤ 3 * C_g * C_dm * γ * 2 ^ d + C_cg + 3 * 2 ^ d * C_cg by positivity]
    refine mul_le_mul_of_nonneg_right ?_ hV
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hw_pos.le) (by positivity)
  have hC₂_bound :
      (γ * C_ls * A * C_sz * C₀') * (Real.log R / R) +
        (3 * C_g * C_dm * C₀' / (w * κ * r)) * R⁻¹ +
        (C_cg * w * r ^ (d - 2)) * R⁻¹ ≤
      C₂ * (Real.log R / R) := by
    have h1 := mul_le_mul_of_nonneg_left hinv_R_le (by positivity : 0 ≤ 3 * C_g * C_dm * C₀' / (w * κ * r))
    have h2 := mul_le_mul_of_nonneg_left hinv_R_le (by positivity : 0 ≤ C_cg * w * r ^ (d - 2))
    have hlogR_pos : 0 ≤ Real.log R / R := div_nonneg (Real.log_nonneg (by linarith)) hR_pos.le
    have h3 := mul_le_mul_of_nonneg_right hC₂_err hlogR_pos
    linarith
  have hleft_expand :
      (R ^ (d - 1))⁻¹ *
        (s * (2 * (1 - 2 * κ) * r) ^ (d - 1) * R ^ (d - 1)
          - 3 * C_g * C_dm / (w * κ * r * R) * (γ * (2 * r * R) ^ d + C₀' * R ^ (d - 1))
          - C_cg * ((r * R) ^ (d - 1) / w +
              (3 * w / (κ * r * R) * R ^ d *
                V +
                3 * 2 ^ d * κ * r ^ (d - 1) * R ^ (d - 1)) +
              w * (r * R) ^ (d - 2))
          - γ * C_ls * A * C_sz * C₀' * R ^ d * (R ^ (-(2 : ℝ)) * Real.log R)) =
      (R ^ (d - 1))⁻¹ * (s * (2 * (1 - 2 * κ) * r) ^ (d - 1) * R ^ (d - 1))
        - (R ^ (d - 1))⁻¹ * (3 * C_g * C_dm / (w * κ * r * R) * (γ * (2 * r * R) ^ d + C₀' * R ^ (d - 1)))
        - (R ^ (d - 1))⁻¹ * (C_cg * ((r * R) ^ (d - 1) / w))
        - (R ^ (d - 1))⁻¹ * (C_cg * (3 * w / (κ * r * R) * R ^ d *
            V))
        - (R ^ (d - 1))⁻¹ * (C_cg * (3 * 2 ^ d * κ * r ^ (d - 1) * R ^ (d - 1)))
        - (R ^ (d - 1))⁻¹ * (C_cg * (w * (r * R) ^ (d - 2)))
        - (γ * C_ls * A * C_sz * C₀') * ((R ^ (d - 1))⁻¹ * (R ^ d * (R ^ (-(2 : ℝ)) * Real.log R))) := by
    ring
  rw [hleft_expand, hmain_eq, hterm_grad, hterm_cg_half, hterm_cg_slab, hterm_cg_w, hterm_log] at hinv_le
  linarith

/-! ### The theorem -/

set_option maxHeartbeats 1000000 in
theorem cube_average [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ κ ∈ Ioc (0 : ℝ) (1 / 4), ∀ w : ℝ, 1 ≤ w → ∀ r ∈ Ioc (0 : ℝ) 1, ∀ C₀ : ℝ, ∃ C₂ : ℝ, 2 ≤ C₂ ∧
    ∀ R : ℝ, C₂ ≤ R → ∀ Ω : Set (E d), IsOpen Ω → volume Ω ≠ ⊤ → volume.real Ω ≤ C₀ * R ^ d →
    ∀ (N : ℕ) (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ), IsBessel Ω v → (∀ k, MeasurableSet (occ k)) →
    (∀ k, (occ k).Nonempty → energy (v k) ≤ mass (v k)) →
    ∫ θ, famExcess θ Ω (occFam v occ θ) ∂(rieszMeasure γ) ≤ C₀ * R ^ (d - 1) →
    ∀ (p : E d) (U : E d ≃ₗᵢ[ℝ] E d),
    surfaceConst γ d * (2 * (1 - 2 * κ) * r) ^ (d - 1) - C₁ * (1 / (w * κ) + κ) * r ^ (d - 1)
      - C₁ * w / (κ * r) * volume.real (cubeAt p U r ∩ symmDiff (dilate R⁻¹ Ω) (halfAt p U))
      - C₂ * (Real.log R / R)
    ≤ (R ^ (d - 1))⁻¹ * ∫ θ, (∫ x in dilate R (closedCubeAt p U ((1 - κ / 2) * r)),
        locDens θ Ω (occFam v occ θ) x) ∂(rieszMeasure γ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C_ls, hCls, hlocal_scaled⟩ := local_scaled hd
  obtain ⟨C_sz, hCsz, hsize_le⟩ := size_le hd1
  obtain ⟨C_cg, hCcg, hcube_general⟩ := cube_general (γ := γ) hd hγ
  obtain ⟨C_g, hCg, hcut_grad⟩ := cut_grad d
  obtain ⟨C_dm, hCdm, hdens_mass⟩ := dens_mass_le hd1
  have hsc_pos : 0 < surfaceConst γ d := surfaceConst_pos hd hγ
  have hγ_pos : 0 < γ := by linarith
  let C₁ : ℝ := (3 * C_g * C_dm * γ * 2 ^ d + C_cg) + 3 * 2 ^ d * C_cg + 3 * C_cg
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, fun κ hκ w hw r hr C₀ => ?_⟩
  have hw_pos : 0 < w := by linarith
  have hκ_pos : 0 < κ := hκ.1
  have hr_pos : 0 < r := hr.1
  let ε₀ : ℝ := κ ^ 2 * r / w
  have hε₀_pos : 0 < ε₀ := by positivity
  obtain ⟨ζ, hζ_smooth, hζ_cs, hζ_nn, hζ_one, hζ_supp⟩ := exists_radial_bump (d := d) hε₀_pos
  have hζ_int : Integrable ζ volume := hζ_smooth.continuous.integrable_of_hasCompactSupport hζ_cs
  have hζ_tf : (fun y => (ζ y : ℂ)) ∈ testFunctions (univ : Set (E d)) := by
    refine ⟨Complex.ofRealCLM.contDiff.comp hζ_smooth, ?_, subset_univ _⟩
    refine HasCompactSupport.of_support_subset_isCompact hζ_cs ?_
    intro y hy
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hy
    exact subset_tsupport ζ hy
  obtain ⟨A_ζ0, hA_ζ0⟩ := fourier_decay hζ_tf (d + 5)
  let A_ζ : ℝ := max A_ζ0 0
  let A : ℝ := (2 * r) ^ d * A_ζ
  have hA_nn : 0 ≤ A := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₀' : ℝ := max C₀ 0
  let C₂_err : ℝ := γ * C_ls * A * C_sz * C₀' +
    3 * C_g * C_dm * C₀' / (w * κ * r) * (Real.log 2)⁻¹ +
    C_cg * w * r ^ (d - 2) * (Real.log 2)⁻¹
  let C₂ : ℝ := max 2 (max (16 * w / r) C₂_err)
  refine ⟨C₂, le_max_left _ _, fun R hR Ω hΩ hvol hvol_le N v occ hv hocc he_le hexcess p U => ?_⟩
  have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
  have hR_pos : 0 < R := by linarith
  have hR16 : 16 * w / r ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hC₂_err : C₂_err ≤ C₂ := (le_max_right _ _).trans (le_max_right _ _)
  haveI : IsFiniteMeasure (rieszMeasure γ) := isFiniteMeasure_rieszMeasure hγ
  have hC₀_le : C₀ ≤ C₀' := le_max_left _ _
  have hC₀'_nn : 0 ≤ C₀' := le_max_right _ _
  have hvol_le' : volume.real Ω ≤ C₀' * R ^ d :=
    hvol_le.trans (mul_le_mul_of_nonneg_right hC₀_le (by positivity))
  have hexcess' : ∫ θ, famExcess θ Ω (occFam v occ θ) ∂(rieszMeasure γ) ≤ C₀' * R ^ (d - 1) :=
    hexcess.trans (mul_le_mul_of_nonneg_right hC₀_le (by positivity))
  obtain ⟨P, f, hP_prob, hP_ae, hlay, hlayS, hf_inv_eq, hf_nn, hf_le_one, hf_supp, hf_smooth, hf_tf, hf_four⟩ :=
    average_cut_props hκ hw hr_pos hR_pos hζ_smooth hζ_cs hζ_nn hζ_one hζ_supp p U
  have hf_fourier : ∀ q : E d, ‖𝓕 (fun x => (f x : ℂ)) q‖ ≤ A * (1 + ‖q‖) ^ (-((d : ℝ) + 5)) := by
    intro q
    have hq := hA_ζ0 q
    have hcast : -((d + 5 : ℕ) : ℝ) = -((d : ℝ) + 5) := by push_cast; ring
    rw [hcast] at hq
    have h1 := hq.trans (mul_le_mul_of_nonneg_right (le_max_left A_ζ0 0) (by positivity))
    refine (hf_four q).trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_))
    simp only [A, A_ζ]
    ring
  obtain ⟨hlhs_int, hstep1⟩ := step_one hd1 hγ hΩ hvol hv hocc hf_smooth hf_nn hf_le_one hf_supp R
  -- the family of cut-offs
  have hF_smooth : ∀ a : ℝ × E d, ContDiff ℝ 1 (fun x => cutAt (R • (p + a.2)) U (a.1 * R) w x ^ 2) := fun a =>
    ((contDiff_cutAt hw_pos).pow 2).of_le (by simp)
  have hF_bound : ∀ (a : ℝ × E d) (x : E d),
      |cutAt (R • (p + a.2)) U (a.1 * R) w x ^ 2| ≤ max 1 (2 * Real.sqrt (C_g / w ^ 2)) ∧
      ‖fderiv ℝ (fun x => cutAt (R • (p + a.2)) U (a.1 * R) w x ^ 2) x‖ ≤
        max 1 (2 * Real.sqrt (C_g / w ^ 2)) := fun a x =>
    ⟨(norm_cut_sq_le hw_pos _ _).trans (le_max_left _ _),
      (norm_fderiv_cutAt_sq_le hw_pos (fun z => (hcut_grad (a.1 * R) w hw_pos z).1) x).trans (le_max_right _ _)⟩
  have hF_meas : Measurable fun q : (ℝ × E d) × E d => cutAt (R • (p + q.1.2)) U (q.1.1 * R) w q.2 ^ 2 :=
    ((cutF_continuous hw_pos R p U).pow 2).measurable
  have hprod_le := integrable_localEnergy_occFam_prod hγ hΩ.measurableSet hvol hv hocc P
    (fun (a : ℝ × E d) x => cutAt (R • (p + a.2)) U (a.1 * R) w x ^ 2) hF_smooth _ hF_bound hF_meas
  have hstep23 := step_two hγ hΩ hvol hv hocc he_le P
    (fun (a : ℝ × E d) x => cutAt (R • (p + a.2)) U (a.1 * R) w x ^ 2) hF_smooth _ hF_bound hF_meas hR2
    hf_inv_eq hlhs_int hf_tf hA_nn hCls hCsz hf_fourier hlocal_scaled hsize_le hvol_le'
  obtain ⟨-, hgrad_int⟩ := grad_prod_integrable hγ hv hocc P hw_pos hcut_grad R p U
  have hfam_int := (integrable_locDens_prod hγ hd1 hΩ.measurableSet hvol hv hocc).2
  have hstep6 := step_six hγ hΩ hvol hv hocc P hκ hw hr_pos hR_pos hCg hCdm hcut_grad p U hP_ae hlay hdens_mass
    hfam_int hexcess'
  obtain ⟨hhalf_int, hstep7⟩ := step_seven hd hΩ P hκ hw hr_pos hR_pos p U hP_ae hlayS
  have hstep4 := step_four hγ hsc_pos.le P hκ hw hr_pos hR_pos hR16 hCcg p U hP_ae
    (fun p' S hS => (hcube_general Ω hΩ hvol N v occ hv hocc p' U S w hw hS).2) hprod_le hgrad_int hhalf_int
  refine final_arith hd hγ_pos hκ hw_pos hr_pos hR2 hCls hCsz hCcg hCg hCdm hA_nn hC₀'_nn measureReal_nonneg rfl
    hC₂_err ?_
  have h7 := mul_le_mul_of_nonneg_left hstep7 hCcg.le
  have h1 := hstep23.trans hstep1
  linarith

end OptimalBalls

end
