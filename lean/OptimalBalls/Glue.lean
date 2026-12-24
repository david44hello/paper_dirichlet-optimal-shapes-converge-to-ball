-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.CellBasic
public import OptimalBalls.Trial

/-! # Gluing cells into a set with a flat wall -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

section Helpers

open scoped RealInnerProductSpace

private def rigid (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) : E d ≃ₜ E d where
  toFun x := U.symm (x - p)
  invFun y := U y + p
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := U.symm.continuous.comp (continuous_id.sub continuous_const)
  continuous_invFun := U.continuous.add continuous_const

private lemma contDiff_rigid (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    ContDiff ℝ ∞ (rigid p U) := by
  change ContDiff ℝ ∞ (fun x => U.symm.toContinuousLinearEquiv.toContinuousLinearMap (x - p))
  exact U.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (contDiff_id.sub contDiff_const)

private lemma hasFDerivAt_rigid (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (x : E d) :
    HasFDerivAt (rigid p U) U.symm.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have hid : HasFDerivAt (fun y : E d => y) (ContinuousLinearMap.id ℝ (E d)) x := hasFDerivAt_id x
  have hconst : HasFDerivAt (fun _ : E d => p) (0 : E d →L[ℝ] E d) x := hasFDerivAt_const p x
  have h1 : HasFDerivAt (fun y : E d => y - p) (ContinuousLinearMap.id ℝ (E d)) x := by
    have hsub := hid.sub hconst
    rw [sub_zero] at hsub
    exact hsub
  have h2 : HasFDerivAt (fun z : E d => U.symm z)
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap (x - p) :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have h3 := h2.comp x h1
  rw [ContinuousLinearMap.comp_id] at h3
  exact h3

private lemma basisFun_repr_eq_inner (x : E d) (k : Fin d) :
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.repr x k =
      ⟪EuclideanSpace.basisFun (Fin d) ℝ k, x⟫ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hx : ∑ j : Fin d, b.toBasis.repr x j • b j = x := by
    simpa [OrthonormalBasis.coe_toBasis] using b.toBasis.sum_repr x
  conv_rhs => rw [← hx]
  rw [inner_sum]
  simp only [real_inner_smul_right]
  rw [Finset.sum_eq_single k]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k]; ring
  · intro j _ hjk
    rw [b.orthonormal.2 (Ne.symm hjk), mul_zero]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma sum_inner_smul_basisFun (x : E d) :
    ∑ j : Fin d, ⟪EuclideanSpace.basisFun (Fin d) ℝ j, x⟫ • EuclideanSpace.basisFun (Fin d) ℝ j = x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hx : ∑ j : Fin d, b.toBasis.repr x j • b j = x := by
    simpa [OrthonormalBasis.coe_toBasis] using b.toBasis.sum_repr x
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hx
  rw [← basisFun_repr_eq_inner]

private lemma abs_det_linearIsometryEquiv (U : E d ≃ₗᵢ[ℝ] E d) :
    |LinearMap.det U.toLinearEquiv.toLinearMap| = 1 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let M : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix b.toBasis b.toBasis U.toLinearEquiv.toLinearMap
  have hM : ∀ k i, M k i = ⟪b k, U (b i)⟫ := by
    intro k i
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    exact basisFun_repr_eq_inner (U (b i)) k
  have hMM : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hM]
    have hsum : ∑ k : Fin d, ⟪b k, U (b i)⟫ * ⟪b k, U (b j)⟫ = ⟪U (b i), U (b j)⟫ := by
      conv_rhs => rw [← sum_inner_smul_basisFun (U (b i))]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_left]
    rw [hsum, U.inner_map_map]
    by_cases hij : i = j
    · subst hij
      simp [real_inner_self_eq_norm_sq, b.orthonormal.1]
    · simp [hij, b.orthonormal.2 hij]
  have hdet : LinearMap.det U.toLinearEquiv.toLinearMap = M.det := by
    simpa [M] using (LinearMap.det_toMatrix b.toBasis U.toLinearEquiv.toLinearMap).symm
  have hsq : M.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hMM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  rw [hdet]
  have habs : |M.det| ^ 2 = 1 := by rw [sq_abs]; exact hsq
  nlinarith [abs_nonneg M.det]

private lemma measurePreserving_linearIsometryEquiv (U : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving U volume volume := by
  refine ⟨U.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply U.continuous.measurable hs]
  have hpre : U ⁻¹' s = U.symm.toLinearEquiv.toLinearMap '' s := by
    ext x
    simp only [mem_preimage, mem_image]
    refine ⟨fun hx => ⟨U x, hx, ?_⟩, fun ⟨y, hy, hyx⟩ => ?_⟩
    · change U.symm (U x) = x; simp
    · change U.symm y = x at hyx; subst hyx; simpa using hy
  rw [hpre, Measure.addHaar_image_linearMap volume U.symm.toLinearEquiv.toLinearMap s,
    abs_det_linearIsometryEquiv U.symm]
  simp

private lemma measurePreserving_rigid (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving (rigid p U) volume volume :=
  (measurePreserving_linearIsometryEquiv U.symm).comp (measurePreserving_sub_right volume p)

private lemma measurePreserving_rigid_symm (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving (rigid p U).symm volume volume :=
  (measurePreserving_add_right volume p).comp (measurePreserving_linearIsometryEquiv U)

private lemma integral_comp_rigid {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (f : E d → F) :
    ∫ x, f (rigid p U x) = ∫ y, f y := by
  have hmp : MeasurePreserving ((rigid p U).toMeasurableEquiv) volume volume :=
    measurePreserving_rigid p U
  exact hmp.integral_comp' f

private lemma setIntegral_comp_rigid {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (s : Set (E d)) (hs : MeasurableSet s) (f : E d → F) :
    ∫ x in rigid p U ⁻¹' s, f (rigid p U x) = ∫ y in s, f y := by
  have hpre : MeasurableSet (rigid p U ⁻¹' s) := hs.preimage (rigid p U).continuous.measurable
  rw [← integral_indicator hpre, ← integral_indicator hs]
  have hcomp : (rigid p U ⁻¹' s).indicator (fun x => f (rigid p U x)) =
      fun x => (s.indicator f) (rigid p U x) := by
    ext x
    by_cases hx : rigid p U x ∈ s <;> simp [hx]
  rw [hcomp]
  exact integral_comp_rigid p U (s.indicator f)

private lemma sum_sq_map_isometry_real (L : E d →ₗ[ℝ] ℝ) (V : E d ≃ₗᵢ[ℝ] E d) :
    ∑ i : Fin d, ‖L (V (EuclideanSpace.single i 1))‖ ^ 2 =
      ∑ j : Fin d, ‖L (EuclideanSpace.single j 1)‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : ∀ i, b i = EuclideanSpace.single i (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (Fin d) ℝ
  let w : E d := ∑ j : Fin d, L (b j) • b j
  have hLw : ∀ x : E d, L x = ⟪w, x⟫ := by
    intro x
    have hx : x = ∑ j : Fin d, ⟪b j, x⟫ • b j := (sum_inner_smul_basisFun x).symm
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, w, sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hparseval : ∀ v : E d, ∑ i : Fin d, ‖⟪b i, v⟫‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    have hv : ⟪∑ i : Fin d, ⟪b i, v⟫ • b i, v⟫ = ⟪v, v⟫ :=
      congrArg (fun z : E d => ⟪z, v⟫) (sum_inner_smul_basisFun v)
    rw [← real_inner_self_eq_norm_sq, ← hv, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, Real.norm_eq_abs, sq_abs, sq]
  have hnorm : ∀ U : E d ≃ₗᵢ[ℝ] E d, ∑ i : Fin d, ‖L (U (b i))‖ ^ 2 = ‖w‖ ^ 2 := by
    intro U
    have h1 : ∀ i, ‖L (U (b i))‖ ^ 2 = ‖⟪b i, U.symm w⟫‖ ^ 2 := by
      intro i
      rw [hLw (U (b i)), real_inner_comm]
      have : ⟪U (b i), w⟫ = ⟪b i, U.symm w⟫ := by
        simpa using U.inner_map_map (b i) (U.symm w)
      rw [this]
    simp_rw [h1]
    rw [hparseval (U.symm w), U.symm.norm_map]
  have hrefl : ∑ j : Fin d, ‖L (b j)‖ ^ 2 = ‖w‖ ^ 2 := by
    simpa using hnorm (LinearIsometryEquiv.refl ℝ (E d))
  simp_rw [← hb]
  rw [hnorm V, hrefl]

private lemma sum_sq_map_isometry_complex (L : E d →ₗ[ℝ] ℂ) (V : E d ≃ₗᵢ[ℝ] E d) :
    ∑ i : Fin d, ‖L (V (EuclideanSpace.single i 1))‖ ^ 2 =
      ∑ j : Fin d, ‖L (EuclideanSpace.single j 1)‖ ^ 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = ‖Complex.reCLM z‖ ^ 2 + ‖Complex.imCLM z‖ ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hnorm, Finset.sum_add_distrib]
  have hre := sum_sq_map_isometry_real (Complex.reCLM.toLinearMap.comp L) V
  have him := sum_sq_map_isometry_real (Complex.imCLM.toLinearMap.comp L) V
  simpa [LinearMap.comp_apply] using congrArg₂ (· + ·) hre him

private lemma gradSq_comp_rigid_real {u : E d → ℝ} (hu : ContDiff ℝ ∞ u)
    (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (x : E d) :
    gradSq (u ∘ rigid p U) x = gradSq u (rigid p U x) := by
  have hdu : DifferentiableAt ℝ u (rigid p U x) := (hu.differentiable (by simp)).differentiableAt
  have hf : fderiv ℝ (u ∘ rigid p U) x =
      (fderiv ℝ u (rigid p U x)).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    (hdu.hasFDerivAt.comp x (hasFDerivAt_rigid p U x)).fderiv
  simp only [gradSq, pd, hf, ContinuousLinearMap.comp_apply]
  exact sum_sq_map_isometry_real (fderiv ℝ u (rigid p U x)).toLinearMap U.symm

private lemma gradSq_comp_rigid_complex {u : E d → ℂ} (hu : ContDiff ℝ ∞ u)
    (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (x : E d) :
    gradSq (u ∘ rigid p U) x = gradSq u (rigid p U x) := by
  have hdu : DifferentiableAt ℝ u (rigid p U x) := (hu.differentiable (by simp)).differentiableAt
  have hf : fderiv ℝ (u ∘ rigid p U) x =
      (fderiv ℝ u (rigid p U x)).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    (hdu.hasFDerivAt.comp x (hasFDerivAt_rigid p U x)).fderiv
  simp only [gradSq, pd, hf, ContinuousLinearMap.comp_apply]
  exact sum_sq_map_isometry_complex (fderiv ℝ u (rigid p U x)).toLinearMap U.symm

private lemma mass_comp_rigid {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E d → F) (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    mass (u ∘ rigid p U) = mass u := by
  unfold mass
  exact integral_comp_rigid p U (fun y => ‖u y‖ ^ 2)

private lemma energy_comp_rigid_complex {u : E d → ℂ} (hu : ContDiff ℝ ∞ u)
    (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) :
    energy (u ∘ rigid p U) = energy u := by
  unfold energy
  have h : (fun x => gradSq (u ∘ rigid p U) x) = fun x => gradSq u (rigid p U x) :=
    funext fun x => gradSq_comp_rigid_complex hu p U x
  rw [h]
  exact integral_comp_rigid p U (gradSq u)

private lemma mass_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    mass (0 : E d → F) = 0 := by
  simp [mass]

private lemma energy_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    energy (0 : E d → F) = 0 := by
  have h0 : ∀ x : E d, fderiv ℝ (0 : E d → F) x = 0 := fun x =>
    (hasFDerivAt_const (0 : F) x).fderiv
  simp [energy, gradSq, pd, h0]

private lemma gradSq_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E d → F) (x : E d) : 0 ≤ gradSq u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma mass_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E d → F) : 0 ≤ mass u :=
  integral_nonneg fun _ => sq_nonneg _

private lemma energy_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E d → F) : 0 ≤ energy u :=
  integral_nonneg fun x => gradSq_nonneg u x

private lemma isOpen_cube (d : ℕ) (r : ℝ) : IsOpen (cube d r) := by
  have h : cube d r = ⋂ i : Fin d, {x : E d | |x i| < r} := by
    ext x; simp [cube]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous) continuous_const

private lemma isBounded_cube (d : ℕ) (r : ℝ) : Bornology.IsBounded (cube d r) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : E d)]
  refine ⟨Real.sqrt (d : ℝ) * max r 0, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * max r 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, (max r 0) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          have hxi : |x i| < r := hx i
          have hm : r ≤ max r 0 := le_max_left r 0
          nlinarith [abs_nonneg (x i)]
      _ = (d : ℝ) * (max r 0) ^ 2 := by simp
  have hnn : 0 ≤ Real.sqrt (d : ℝ) * max r 0 :=
    mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
  nlinarith [norm_nonneg x]

private lemma isBounded_cubeAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    Bornology.IsBounded (cubeAt p U r) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E d)).mp (isBounded_cube d r)
  rw [Metric.isBounded_iff_subset_closedBall p]
  refine ⟨R, fun x hx => ?_⟩
  have h1 : U.symm (x - p) ∈ Metric.closedBall 0 R := hR hx
  rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] at h1
  rwa [Metric.mem_closedBall, dist_eq_norm]

private lemma measure_cubeAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    volume (cubeAt p U r) = volume (cube d r) := by
  have hmp := measurePreserving_rigid p U
  have hs := (isOpen_cube d r).measurableSet
  calc volume (cubeAt p U r)
      = volume (rigid p U ⁻¹' cube d r) := rfl
    _ = (Measure.map (rigid p U) volume) (cube d r) := (Measure.map_apply hmp.measurable hs).symm
    _ = volume (cube d r) := by rw [hmp.map_eq]

private lemma isFiniteMeasure_restrict_of_isBounded {s : Set (E d)} (hs : Bornology.IsBounded s) :
    IsFiniteMeasure (volume.restrict s) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩

private lemma tsupport_comp_homeo {F : Type*} [Zero F] (e : E d ≃ₜ E d) (f : E d → F) :
    tsupport (f ∘ e) = e ⁻¹' tsupport f := by
  simp only [tsupport]
  have hsupp : Function.support (f ∘ e) = e ⁻¹' Function.support f := rfl
  rw [hsupp, ← e.preimage_closure]

private lemma mem_tsupport_of_eqOn {F : Type*} [Zero F] {f g : E d → F} {U : Set (E d)}
    (hU : IsOpen U) {x : E d} (hxU : x ∈ U) (heq : ∀ y ∈ U, f y = g y) (hx : x ∈ tsupport f) :
    x ∈ tsupport g := by
  rw [tsupport, mem_closure_iff] at hx ⊢
  intro V hV hxV
  obtain ⟨y, ⟨hyV, hyU⟩, hyf⟩ := hx (V ∩ U) (hV.inter hU) ⟨hxV, hxU⟩
  refine ⟨y, hyV, ?_⟩
  rw [Function.mem_support] at hyf ⊢
  rwa [← heq y hyU]

private lemma eq_zero_and_gradSq_eq_zero_of_notMem_tsupport {u : E d → ℝ} {x : E d}
    (hx : x ∉ tsupport u) : u x = 0 ∧ gradSq u x = 0 := by
  have hnhds : (tsupport u)ᶜ ∈ 𝓝 x :=
    (isClosed_closure (s := Function.support u)).isOpen_compl.mem_nhds hx
  have hev : u =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hnhds] with y hy
    by_contra hne
    exact hy (subset_closure hne)
  refine ⟨hev.eq_of_nhds, ?_⟩
  have hfd : fderiv ℝ u x = 0 := by
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  simp [gradSq, pd, hfd]

private lemma continuous_gradSq_real {u : E d → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (gradSq u) := by
  unfold gradSq
  refine continuous_finsetSum _ fun i _ => ?_
  refine (Continuous.norm ?_).pow 2
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  exact hfd.clm_apply continuous_const

private lemma hasCompactSupport_of_support_subset {F : Type*} [Zero F] {f : E d → F}
    {K : Set (E d)} (hK : IsCompact K) (h : Function.support f ⊆ K) :
    HasCompactSupport f :=
  hK.of_isClosed_subset isClosed_closure (closure_minimal h hK.isClosed)

private lemma integrable_gradSq_real {u : E d → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    Integrable (gradSq u) := by
  refine (continuous_gradSq_real hu).integrable_of_hasCompactSupport ?_
  refine hasCompactSupport_of_support_subset huc fun x hx => ?_
  by_contra hnt
  exact hx (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport hnt).2

private lemma integrable_sq_real {u : E d → ℝ} (hu : Continuous u) (huc : HasCompactSupport u) :
    Integrable (fun x => u x ^ 2) := by
  refine (hu.pow 2).integrable_of_hasCompactSupport ?_
  refine hasCompactSupport_of_support_subset huc fun x hx => ?_
  apply subset_closure
  intro hux
  exact hx (by simp [hux])

private lemma integral_iUnion_fin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {s : Fin n → Set (E d)}
    (hdisj : Pairwise fun i j => Disjoint (s i) (s j))
    (hmeas : ∀ i, MeasurableSet (s i))
    {f : E d → F} (hf : Integrable f) :
    ∫ x in ⋃ i, s i, f x = ∑ i, ∫ x in s i, f x := by
  have hm : MeasurableSet (⋃ i, s i) := MeasurableSet.iUnion hmeas
  rw [← integral_indicator hm]
  have hind : (⋃ i, s i).indicator f = fun x => ∑ i, (s i).indicator f x := by
    ext x
    by_cases hx : ∃ i, x ∈ s i
    · obtain ⟨i, hi⟩ := hx
      have hmem : x ∈ ⋃ j, s j := mem_iUnion.mpr ⟨i, hi⟩
      rw [indicator_of_mem hmem, Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        have hj : x ∉ s j := fun h => Set.disjoint_left.mp (hdisj hji) h hi
        simp [hj]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    · have hmem : x ∉ ⋃ j, s j := by simpa [mem_iUnion] using hx
      simp only [hmem, not_false_eq_true, indicator_of_notMem]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : x ∉ s j := fun h => hx ⟨j, h⟩
      simp [hj]
  rw [hind, integral_finsetSum _ fun i _ => hf.indicator (hmeas i)]
  refine Finset.sum_congr rfl fun i _ => integral_indicator (hmeas i)

private lemma continuous_kin : Continuous (kin (d := d)) :=
  (continuous_const.mul continuous_norm).pow 2

private lemma norm_le_of_kin_lt {ξ : E d} {θ : ℝ} (h : kin ξ < θ) :
    ‖ξ‖ ≤ max θ 0 + 1 := by
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h1 : ‖ξ‖ ^ 2 ≤ kin ξ := by
    unfold kin
    rw [mul_pow]
    have h2 : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖ξ‖]
  have hm : θ ≤ max θ 0 := le_max_left θ 0
  have hm0 : 0 ≤ max θ 0 := le_max_right θ 0
  nlinarith [norm_nonneg ξ]

private lemma seaEnergy_nonneg (d : ℕ) (θ : ℝ) : 0 ≤ seaEnergy d θ :=
  integral_nonneg fun _ => le_max_right _ _

private lemma integrable_max_sub_kin (θ : ℝ) :
    Integrable (fun ξ : E d => max (θ - kin ξ) 0) := by
  refine ((continuous_const.sub continuous_kin).max continuous_const).integrable_of_hasCompactSupport ?_
  refine hasCompactSupport_of_support_subset (isCompact_closedBall (0 : E d) (max θ 0 + 1))
    fun ξ hξ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hpos : 0 < θ - kin ξ := by
    by_contra hle
    have h0 : max (θ - kin ξ) 0 = 0 := max_eq_right (not_lt.mp hle)
    exact hξ h0
  exact norm_le_of_kin_lt (by linarith)

private lemma seaEnergy_mono {θ θ' : ℝ} (h : θ ≤ θ') :
    seaEnergy d θ ≤ seaEnergy d θ' :=
  integral_mono (integrable_max_sub_kin θ) (integrable_max_sub_kin θ') fun ξ =>
    max_le_max_right 0 (by linarith)

private lemma seaKinetic_nonneg (d : ℕ) (θ : ℝ) : 0 ≤ seaKinetic d θ :=
  integral_nonneg fun _ => sq_nonneg _

private lemma seaKinetic_mono {θ θ' : ℝ} (h : θ ≤ θ') :
    seaKinetic d θ ≤ seaKinetic d θ' := by
  let s' : Set (E d) := {ξ : E d | kin ξ < θ'}
  have hsub : s' ⊆ Metric.closedBall (0 : E d) (max θ' 0 + 1) := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_kin_lt hξ
  have hs'_meas : MeasurableSet s' := (isOpen_lt continuous_kin continuous_const).measurableSet
  have hint : IntegrableOn (kin (d := d)) s' := by
    haveI := isFiniteMeasure_restrict_of_isBounded (Metric.isBounded_closedBall.subset hsub)
    refine (integrable_const (max θ' 0)).mono' continuous_kin.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs'_meas] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_trans (le_of_lt hξ) (le_max_left θ' 0)
  refine setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _) ?_
  exact Eventually.of_forall fun ξ (hξ : kin ξ < θ) => lt_of_lt_of_le hξ h

end Helpers

/-- The pair (trace, kinetic energy) `(T,K)` is achieved by an admissible state on `Ω`; only the consequence for the
Riesz means is kept. -/
def Achieves (Ω : Set (E d)) (T K : ℝ) : Prop := ∀ θ : ℝ, θ * T - K ≤ rieszMean 1 Ω θ

set_option maxHeartbeats 1000000 in
theorem glue [NeZero d] (c : Cell d) : ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (p : Fin n → E d) (U : Fin n → E d ≃ₗᵢ[ℝ] E d)
    (P : Set (E d)) (Ψ₀ : E d → ℝ), IsOpen P → Bornology.IsBounded P → ContDiff ℝ ∞ Ψ₀ → (∀ x, 0 ≤ Ψ₀ x) →
    (∀ x, Ψ₀ x ≤ 1) → tsupport Ψ₀ ⊆ P →
    Pairwise (fun i j => Disjoint (cubeAt (p i) (U i) c.S) (cubeAt (p j) (U j) c.S)) →
    (∀ i, ∀ x ∈ cubeAt (p i) (U i) c.S, (x ∈ P ↔ x ∈ halfAt (p i) (U i))) →
    (∀ i, ∀ x ∈ cubeAt (p i) (U i) c.S, Ψ₀ x = wall ((U i).symm (x - p i) 0)) →
    (∃ x ∈ P, ∀ i, x ∉ cubeAt (p i) (U i) c.S) →
    ∃ Ω : Set (E d), IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧
      (∀ x, (∀ i, x ∉ cubeAt (p i) (U i) c.S) → (x ∈ Ω ↔ x ∈ P)) ∧
      (∀ θ ∈ Ioc (0 : ℝ) 1, ∃ T K : ℝ, Achieves Ω T K ∧
        seaEnergy d θ * volume.real Ω - (θ * T - K) ≤ n * (c.sea θ + c.states θ)
          + B * ∫ x in P \ ⋃ i, cubeAt (p i) (U i) c.S, (gradSq Ψ₀ x + (1 - Ψ₀ x ^ 2)) ∧
        |T - seaDensity d θ * volume.real Ω|
          ≤ B * (n + ∫ x in P \ ⋃ i, cubeAt (p i) (U i) c.S, (gradSq Ψ₀ x + (1 - Ψ₀ x ^ 2)))) ∧
      (∀ τ ∈ Ioc (0 : ℝ) 2, ∃ T K : ℝ, Achieves Ω T K ∧
        |T - seaDensity d τ * volume.real Ω|
          ≤ B * (n + ∫ x in P \ ⋃ i, cubeAt (p i) (U i) c.S, (gradSq Ψ₀ x + (1 - Ψ₀ x ^ 2))) ∧
        |K - seaKinetic d τ * volume.real Ω|
          ≤ B * (n + ∫ x in P \ ⋃ i, cubeAt (p i) (U i) c.S, (gradSq Ψ₀ x + (1 - Ψ₀ x ^ 2)))) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  let V_cube : ℝ := volume.real (cube d c.S)
  let C_grad : ℝ := ∫ y in cube d c.S, gradSq c.ψ y
  let M_G : ℝ := ∑ l : Fin c.n, mass (c.G l)
  have hV_nn : 0 ≤ V_cube := ENNReal.toReal_nonneg
  have hC_nn : 0 ≤ C_grad := integral_nonneg fun y => gradSq_nonneg c.ψ y
  have hMG_nn : 0 ≤ M_G := Finset.sum_nonneg fun l _ => mass_nonneg (c.G l)
  have hρ2_nn : 0 ≤ seaDensity d 2 := ENNReal.toReal_nonneg
  have hL2_nn : 0 ≤ seaEnergy d 2 := seaEnergy_nonneg d 2
  have ht2_nn : 0 ≤ seaKinetic d 2 := seaKinetic_nonneg d 2
  let B : ℝ := 1 + M_G + seaEnergy d 2 + seaDensity d 2 * (1 + V_cube + C_grad)
    + seaKinetic d 2 * (1 + V_cube)
  have hB_pos : 0 < B := by dsimp only [B]; nlinarith
  have hMG_le_B : M_G ≤ B := by dsimp only [B]; nlinarith
  have hL2_le_B : seaEnergy d 2 ≤ B := by dsimp only [B]; nlinarith
  have hρ2_le_B : seaDensity d 2 ≤ B := by dsimp only [B]; nlinarith
  have hρ2V_le_B : seaDensity d 2 * V_cube ≤ B := by dsimp only [B]; nlinarith
  have hρ2C_le_B : seaDensity d 2 * C_grad ≤ B := by dsimp only [B]; nlinarith
  have ht2_le_B : seaKinetic d 2 ≤ B := by dsimp only [B]; nlinarith
  have ht2V_le_B : seaKinetic d 2 * V_cube ≤ B := by dsimp only [B]; nlinarith
  refine ⟨B, hB_pos, ?_⟩
  intro n p U P Ψ₀ hP_open hP_bdd hΨ₀_smooth hΨ₀_nn hΨ₀_le hΨ₀_tsupp
    hdisj hP_half hΨ₀_wall hP_out
  let κ : Fin n → E d ≃ₜ E d := fun i => rigid (p i) (U i)
  let Q : Fin n → Set (E d) := fun i => cubeAt (p i) (U i) c.S
  let K : Fin n → Set (E d) := fun i => κ i ⁻¹' c.K
  let O : Fin n → Set (E d) := fun i => κ i ⁻¹' c.O
  let ψ : Fin n → E d → ℝ := fun i => c.ψ ∘ κ i
  let Q_union : Set (E d) := ⋃ i, Q i
  let K_union : Set (E d) := ⋃ i, K i
  have hdisjQ : Pairwise fun i j => Disjoint (Q i) (Q j) := hdisj
  have hQ_eq : ∀ i, Q i = κ i ⁻¹' cube d c.S := fun _ => rfl
  have hQ_open : ∀ i, IsOpen (Q i) := fun i =>
    (isOpen_cube d c.S).preimage (κ i).continuous
  have hQ_meas : ∀ i, MeasurableSet (Q i) := fun i => (hQ_open i).measurableSet
  have hQ_bdd : ∀ i, Bornology.IsBounded (Q i) := fun i => isBounded_cubeAt (p i) (U i) c.S
  have hQ_union_open : IsOpen Q_union := isOpen_iUnion hQ_open
  have hQ_union_meas : MeasurableSet Q_union := hQ_union_open.measurableSet
  have hK_sub_Q : ∀ i, K i ⊆ Q i := fun i => preimage_mono c.K_subset
  have hK_compact : ∀ i, IsCompact (K i) := fun i => by
    have h : K i = (κ i).symm '' c.K := by
      ext x
      simp only [K, mem_preimage, mem_image]
      exact ⟨fun hx => ⟨κ i x, hx, (κ i).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ => by subst hyx; simpa using hy⟩
    rw [h]
    exact c.isCompact_K.image (κ i).symm.continuous
  have hK_union_compact : IsCompact K_union := isCompact_iUnion hK_compact
  have hK_union_closed : IsClosed K_union := hK_union_compact.isClosed
  have hO_open : ∀ i, IsOpen (O i) := fun i => c.isOpen_O.preimage (κ i).continuous
  -- Glued open set Ω
  let Ω : Set (E d) := (P \ K_union) ∪ ⋃ i, (O i ∩ Q i)
  have hΩ_open : IsOpen Ω :=
    (hP_open.sdiff hK_union_closed).union (isOpen_iUnion fun i => (hO_open i).inter (hQ_open i))
  have hΩ_bdd : Bornology.IsBounded Ω := by
    refine (hP_bdd.subset sdiff_subset).union ?_
    exact Bornology.isBounded_iUnion.mpr fun i => (hQ_bdd i).subset inter_subset_right
  have hΩ_vol_ne_top : volume Ω ≠ ⊤ := hΩ_bdd.measure_lt_top.ne
  have hΩ_out : ∀ x, (∀ i, x ∉ Q i) → (x ∈ Ω ↔ x ∈ P) := by
    intro x hx
    have hxK : x ∉ K_union := by
      simp only [K_union, mem_iUnion, not_exists]
      exact fun i hi => hx i (hK_sub_Q i hi)
    have hxOQ : x ∉ ⋃ i, (O i ∩ Q i) := by
      simp only [mem_iUnion, mem_inter_iff, not_exists, not_and]
      exact fun i _ hi => hx i hi
    simp only [Ω, mem_union, Set.mem_sdiff, hxK, not_false_eq_true, and_true, hxOQ, or_false]
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨x, hxP, hxQ⟩ := hP_out
    exact ⟨x, (hΩ_out x hxQ).mpr hxP⟩
  have hΩ_in : ∀ i, ∀ x ∈ Q i, (x ∈ Ω ↔ x ∈ O i) := by
    intro i x hxQ
    constructor
    · rintro (⟨hxP, hxK⟩ | hxOQ)
      · have hnotK : κ i x ∉ c.K := fun h => hxK (mem_iUnion.mpr ⟨i, h⟩)
        have hhalf : κ i x ∈ halfSpace d := (hP_half i x hxQ).mp hxP
        exact (c.O_eq (κ i x) hnotK).mpr hhalf
      · obtain ⟨j, hjO, hjQ⟩ := mem_iUnion.mp hxOQ
        have hji : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisjQ hne) hjQ hxQ
        subst hji
        exact hjO
    · intro hxO
      exact Or.inr (mem_iUnion.mpr ⟨i, hxO, hxQ⟩)
  -- Glued sea amplitude Ψ
  let Ψ : E d → ℝ := fun x => Ψ₀ x + ∑ i : Fin n, (Q i).indicator (fun y => ψ i y - Ψ₀ y) x
  have hΨ_in : ∀ i, ∀ x ∈ Q i, Ψ x = ψ i x := by
    intro i x hxQ
    dsimp only [Ψ]
    rw [Finset.sum_eq_single i]
    · simp [hxQ]
    · intro j _ hji
      have hnj : x ∉ Q j := fun hj => Set.disjoint_left.mp (hdisjQ hji) hj hxQ
      simp [hnj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hΨ_out_Q : ∀ x, (∀ i, x ∉ Q i) → Ψ x = Ψ₀ x := by
    intro x hx
    dsimp only [Ψ]
    have hsum : ∑ i : Fin n, (Q i).indicator (fun y => ψ i y - Ψ₀ y) x = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hx i]
    rw [hsum, add_zero]
  have hΨ_out_K : ∀ x, x ∉ K_union → Ψ x = Ψ₀ x := by
    intro x hxK
    by_cases hQ : ∃ i, x ∈ Q i
    · obtain ⟨i, hxQ⟩ := hQ
      rw [hΨ_in i x hxQ]
      have hnotK : κ i x ∉ c.K := fun h => hxK (mem_iUnion.mpr ⟨i, h⟩)
      rw [show ψ i x = c.ψ (κ i x) from rfl, c.ψ_eq (κ i x) hnotK]
      exact (hΨ₀_wall i x hxQ).symm
    · exact hΨ_out_Q x (fun i hi => hQ ⟨i, hi⟩)
  have hΨ_smooth : ContDiff ℝ ∞ Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hQ : ∃ i, x ∈ Q i
    · obtain ⟨i, hxQ⟩ := hQ
      have hsm : ContDiff ℝ ∞ (ψ i) := c.smooth_ψ.comp (contDiff_rigid (p i) (U i))
      have hev : Ψ =ᶠ[𝓝 x] ψ i := by
        filter_upwards [(hQ_open i).mem_nhds hxQ] with y hy
        exact hΨ_in i y hy
      exact hsm.contDiffAt.congr_of_eventuallyEq hev
    · have hxK : x ∉ K_union := by
        simp only [K_union, mem_iUnion, not_exists]
        exact fun i hi => hQ ⟨i, hK_sub_Q i hi⟩
      have hev : Ψ =ᶠ[𝓝 x] Ψ₀ := by
        filter_upwards [hK_union_closed.isOpen_compl.mem_nhds hxK] with y hy
        exact hΨ_out_K y hy
      exact hΨ₀_smooth.contDiffAt.congr_of_eventuallyEq hev
  have hΨ_nn : ∀ x, 0 ≤ Ψ x := by
    intro x
    by_cases hQ : ∃ i, x ∈ Q i
    · obtain ⟨i, hxQ⟩ := hQ
      rw [hΨ_in i x hxQ]
      exact c.nonneg_ψ (κ i x)
    · rw [hΨ_out_Q x (fun i hi => hQ ⟨i, hi⟩)]
      exact hΨ₀_nn x
  have hΨ_le : ∀ x, Ψ x ≤ 1 := by
    intro x
    by_cases hQ : ∃ i, x ∈ Q i
    · obtain ⟨i, hxQ⟩ := hQ
      rw [hΨ_in i x hxQ]
      exact c.le_one_ψ (κ i x)
    · rw [hΨ_out_Q x (fun i hi => hQ ⟨i, hi⟩)]
      exact hΨ₀_le x
  have hΨ_tsupp : tsupport Ψ ⊆ Ω := by
    intro x hx
    by_cases hQ : ∃ i, x ∈ Q i
    · obtain ⟨i, hxQ⟩ := hQ
      have hxt : x ∈ tsupport (ψ i) :=
        mem_tsupport_of_eqOn (hQ_open i) hxQ (hΨ_in i) hx
      rw [show ψ i = c.ψ ∘ κ i from rfl, tsupport_comp_homeo (κ i) c.ψ] at hxt
      exact (hΩ_in i x hxQ).mpr (c.tsupport_ψ hxt)
    · have hxK : x ∉ K_union := by
        simp only [K_union, mem_iUnion, not_exists]
        exact fun i hi => hQ ⟨i, hK_sub_Q i hi⟩
      have hxt : x ∈ tsupport Ψ₀ :=
        mem_tsupport_of_eqOn hK_union_closed.isOpen_compl hxK hΨ_out_K hx
      exact Or.inl ⟨hΨ₀_tsupp hxt, hxK⟩
  have hΨ_compact : HasCompactSupport Ψ :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hΩ_bdd.subset hΨ_tsupp⟩
  have hΨ₀_compact : HasCompactSupport Ψ₀ :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hP_bdd.subset hΨ₀_tsupp⟩
  have hΨ_grad_in : ∀ i, ∀ x ∈ Q i, gradSq Ψ x = gradSq c.ψ (κ i x) := by
    intro i x hxQ
    have hev : Ψ =ᶠ[𝓝 x] ψ i := by
      filter_upwards [(hQ_open i).mem_nhds hxQ] with y hy
      exact hΨ_in i y hy
    have hfd : fderiv ℝ Ψ x = fderiv ℝ (ψ i) x := hev.fderiv_eq
    have h1 : gradSq Ψ x = gradSq (ψ i) x := by simp only [gradSq, pd, hfd]
    rw [h1]
    exact gradSq_comp_rigid_real c.smooth_ψ (p i) (U i) x
  have hΨ_grad_out : ∀ x, x ∉ K_union → gradSq Ψ x = gradSq Ψ₀ x := by
    intro x hxK
    have hev : Ψ =ᶠ[𝓝 x] Ψ₀ := by
      filter_upwards [hK_union_closed.isOpen_compl.mem_nhds hxK] with y hy
      exact hΨ_out_K y hy
    have hfd : fderiv ℝ Ψ x = fderiv ℝ Ψ₀ x := hev.fderiv_eq
    simp only [gradSq, pd, hfd]
  -- Integrability and reusable bounds for Ψ and Ω
  have hΨ_grad_int : Integrable (gradSq Ψ) := integrable_gradSq_real hΨ_smooth hΨ_compact
  have hΨ_sq_int : Integrable (fun x => Ψ x ^ 2) := integrable_sq_real hΨ_smooth.continuous hΨ_compact
  have hΨ₀_grad_int : Integrable (gradSq Ψ₀) := integrable_gradSq_real hΨ₀_smooth hΨ₀_compact
  have hΨ₀_sq_int : Integrable (fun x => Ψ₀ x ^ 2) := integrable_sq_real hΨ₀_smooth.continuous hΨ₀_compact
  have hΩ_ind_int : Integrable (Ω.indicator (1 : E d → ℝ)) := by
    rw [integrable_indicator_iff hΩ_open.measurableSet]
    haveI := isFiniteMeasure_restrict_of_isBounded hΩ_bdd
    exact integrable_const (1 : ℝ)
  have hΩ_vol_eq : ∫ x, Ω.indicator (1 : E d → ℝ) x = volume.real Ω := by
    rw [integral_indicator hΩ_open.measurableSet]
    change ∫ _ in Ω, (1 : ℝ) = volume.real Ω
    rw [setIntegral_const, smul_eq_mul, mul_one]
  have hmass_Ψ_eq : mass Ψ = ∫ x, Ψ x ^ 2 := by
    simp only [mass, Real.norm_eq_abs, sq_abs]
  have hQ_vol : ∀ i, volume.real (Q i) = V_cube := fun i => by
    dsimp only [V_cube, Measure.real]
    congr 1
    exact measure_cubeAt (p i) (U i) c.S
  let S_out : Set (E d) := P \ Q_union
  have hS_out_meas : MeasurableSet S_out := hP_open.measurableSet.diff hQ_union_meas
  have hS_out_bdd : Bornology.IsBounded S_out := hP_bdd.subset sdiff_subset
  let I₀ : ℝ := ∫ x in S_out, (gradSq Ψ₀ x + (1 - Ψ₀ x ^ 2))
  have hI₀_int : IntegrableOn (fun x => gradSq Ψ₀ x + (1 - Ψ₀ x ^ 2)) S_out := by
    haveI := isFiniteMeasure_restrict_of_isBounded hS_out_bdd
    exact hΨ₀_grad_int.integrableOn.add ((integrable_const (1 : ℝ)).sub hΨ₀_sq_int.integrableOn)
  have hI₀_nn : 0 ≤ I₀ :=
    integral_nonneg fun x => add_nonneg (gradSq_nonneg Ψ₀ x) (by nlinarith [hΨ₀_nn x, hΨ₀_le x])
  -- Reusable bound on volume.real Ω - mass Ψ
  have hvol_sub_mass_eq : volume.real Ω - mass Ψ = ∫ x, (Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2) := by
    rw [integral_sub hΩ_ind_int hΨ_sq_int, hΩ_vol_eq, hmass_Ψ_eq]
  have hdiff_nn : ∀ x, 0 ≤ Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2 := by
    intro x
    by_cases hx : x ∈ Ω
    · simp only [hx, indicator_of_mem, Pi.one_apply]
      nlinarith [hΨ_nn x, hΨ_le x]
    · have hnt : x ∉ tsupport Ψ := fun h => hx (hΨ_tsupp h)
      have h0 : Ψ x = 0 := (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport hnt).1
      simp [hx, h0]
  have hdiff_le_one : ∀ x, Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2 ≤ 1 := by
    intro x
    by_cases hx : x ∈ Ω
    · simp only [hx, indicator_of_mem, Pi.one_apply]
      nlinarith [sq_nonneg (Ψ x)]
    · simp only [hx, not_false_eq_true, indicator_of_notMem]
      nlinarith [sq_nonneg (Ψ x)]
  have hvol_sub_mass : 0 ≤ volume.real Ω - mass Ψ ∧ volume.real Ω - mass Ψ ≤ (n : ℝ) * V_cube + I₀ := by
    rw [hvol_sub_mass_eq]
    refine ⟨integral_nonneg hdiff_nn, ?_⟩
    have hg_int : Integrable (fun x => Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2) :=
      hΩ_ind_int.sub hΨ_sq_int
    rw [← integral_add_compl hQ_union_meas hg_int]
    have h1 : ∫ x in Q_union, (Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2) ≤ (n : ℝ) * V_cube := by
      rw [integral_iUnion_fin hdisjQ hQ_meas hg_int]
      calc ∑ i : Fin n, ∫ x in Q i, (Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2)
          ≤ ∑ i : Fin n, ∫ _x in Q i, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            haveI := isFiniteMeasure_restrict_of_isBounded (hQ_bdd i)
            exact setIntegral_mono_on hg_int.integrableOn (integrable_const (1 : ℝ))
              (hQ_meas i) fun x _ => hdiff_le_one x
        _ = ∑ i : Fin n, V_cube := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [setIntegral_const, smul_eq_mul, mul_one, hQ_vol i]
        _ = (n : ℝ) * V_cube := by simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∫ x in Q_unionᶜ, (Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2) ≤ I₀ := by
      have heq_set : ∫ x in Q_unionᶜ, (Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2) =
          ∫ x in S_out, (Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2) := by
        rw [← integral_indicator hQ_union_meas.compl, ← integral_indicator hS_out_meas]
        congr 1; ext x
        by_cases hxQ : x ∈ Q_union
        · have hxS : x ∉ S_out := fun h => h.2 hxQ
          simp [hxQ, hxS]
        · by_cases hxP : x ∈ P
          · have hxS : x ∈ S_out := ⟨hxP, hxQ⟩
            simp [hxQ, hxS]
          · have hxS : x ∉ S_out := fun h => hxP h.1
            have hxQ' : ∀ i, x ∉ Q i := fun i hi => hxQ (mem_iUnion.mpr ⟨i, hi⟩)
            have hxΩ : x ∉ Ω := fun h => hxP ((hΩ_out x hxQ').mp h)
            have hnt : x ∉ tsupport Ψ := fun h => hxΩ (hΨ_tsupp h)
            have h0 : Ψ x = 0 := (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport hnt).1
            simp [hxQ, hxS, hxΩ, h0]
      rw [heq_set]
      refine setIntegral_mono_on hg_int.integrableOn hI₀_int hS_out_meas fun x hx => ?_
      have hxQ' : ∀ i, x ∉ Q i := fun i hi => hx.2 (mem_iUnion.mpr ⟨i, hi⟩)
      have hxΩ : x ∈ Ω := (hΩ_out x hxQ').mpr hx.1
      have hΨx : Ψ x = Ψ₀ x := hΨ_out_Q x hxQ'
      simp only [hxΩ, indicator_of_mem, Pi.one_apply, hΨx]
      linarith [gradSq_nonneg Ψ₀ x]
    linarith
  -- Reusable bound on energy Ψ
  have henergy_Ψ : 0 ≤ energy Ψ ∧ energy Ψ ≤ (n : ℝ) * C_grad + I₀ := by
    refine ⟨energy_nonneg Ψ, ?_⟩
    unfold energy
    rw [← integral_add_compl hQ_union_meas hΨ_grad_int]
    have h1 : ∫ x in Q_union, gradSq Ψ x = (n : ℝ) * C_grad := by
      rw [integral_iUnion_fin hdisjQ hQ_meas hΨ_grad_int]
      have hi : ∀ i : Fin n, ∫ x in Q i, gradSq Ψ x = C_grad := by
        intro i
        rw [setIntegral_congr_fun (hQ_meas i) (hΨ_grad_in i)]
        exact setIntegral_comp_rigid (p i) (U i) (cube d c.S) (isOpen_cube d c.S).measurableSet
          (gradSq c.ψ)
      rw [Finset.sum_congr rfl fun i _ => hi i]
      simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∫ x in Q_unionᶜ, gradSq Ψ x ≤ I₀ := by
      have heq_set : ∫ x in Q_unionᶜ, gradSq Ψ x = ∫ x in S_out, gradSq Ψ x := by
        rw [← integral_indicator hQ_union_meas.compl, ← integral_indicator hS_out_meas]
        congr 1; ext x
        by_cases hxQ : x ∈ Q_union
        · have hxS : x ∉ S_out := fun h => h.2 hxQ
          simp [hxQ, hxS]
        · by_cases hxP : x ∈ P
          · have hxS : x ∈ S_out := ⟨hxP, hxQ⟩
            simp [hxQ, hxS]
          · have hxS : x ∉ S_out := fun h => hxP h.1
            have hxQ' : ∀ i, x ∉ Q i := fun i hi => hxQ (mem_iUnion.mpr ⟨i, hi⟩)
            have hxΩ : x ∉ Ω := fun h => hxP ((hΩ_out x hxQ').mp h)
            have hnt : x ∉ tsupport Ψ := fun h => hxΩ (hΨ_tsupp h)
            have h0 : gradSq Ψ x = 0 := (eq_zero_and_gradSq_eq_zero_of_notMem_tsupport hnt).2
            simp [hxQ, hxS, h0]
      rw [heq_set]
      refine setIntegral_mono_on hΨ_grad_int.integrableOn hI₀_int hS_out_meas fun x hx => ?_
      have hxK : x ∉ K_union := by
        simp only [K_union, mem_iUnion, not_exists]
        exact fun i hi => hx.2 (mem_iUnion.mpr ⟨i, hK_sub_Q i hi⟩)
      rw [hΨ_grad_out x hxK]
      nlinarith [hΨ₀_nn x, hΨ₀_le x]
    linarith
  -- Package the result
  refine ⟨Ω, hΩ_open, hΩ_ne, hΩ_bdd, hΩ_out, ?_, ?_⟩
  · -- Part 1: θ ∈ Ioc 0 1
    classical
    intro θ hθ
    let Gθ : Fin n × Fin c.n → E d → ℂ := fun ⟨i, l⟩ x =>
      if θ ∈ c.occ l then c.G l (κ i x) else 0
    have hGθ_mem : ∀ il : Fin n × Fin c.n, Gθ il ∈ testFunctions Ω := by
      rintro ⟨i, l⟩
      by_cases hocc : θ ∈ c.occ l
      · have hfn : Gθ (i, l) = c.G l ∘ κ i := by
          ext x; simp [Gθ, hocc]
        rw [hfn]
        refine ⟨(c.smooth_G l).comp (contDiff_rigid (p i) (U i)), ?_, ?_⟩
        · have hts : tsupport (c.G l ∘ κ i) ⊆ K i := by
            rw [tsupport_comp_homeo (κ i) (c.G l)]
            exact preimage_mono fun y hy => (c.tsupport_G l hy).2
          exact (hK_compact i).of_isClosed_subset isClosed_closure hts
        · rw [tsupport_comp_homeo (κ i) (c.G l)]
          intro x hx
          have hxO : x ∈ O i := (c.tsupport_G l hx).1
          have hxQ : x ∈ Q i := hK_sub_Q i (c.tsupport_G l hx).2
          exact (hΩ_in i x hxQ).mpr hxO
      · have hfn : Gθ (i, l) = 0 := by
          ext x; simp [Gθ, hocc]
        rw [hfn]
        exact (testFunctions Ω).zero_mem
    have hGθ_dom : ∀ h : E d → ℂ, MemLp h 2 →
        ∑ il : Fin n × Fin c.n, ‖ip (Gθ il) h‖ ^ 2 ≤ ∫ x, (1 - Ψ x ^ 2) * ‖h x‖ ^ 2 := by
      intro h hh
      rw [Fintype.sum_prod_type]
      have hterm : ∀ i : Fin n, ∑ l : Fin c.n, ‖ip (Gθ (i, l)) h‖ ^ 2 ≤
          ∫ x in Q i, (1 - Ψ x ^ 2) * ‖h x‖ ^ 2 := by
        intro i
        let hi : E d → ℂ := (cube d c.S).indicator (h ∘ (κ i).symm)
        have hhi : MemLp hi 2 :=
          (hh.comp_measurePreserving (measurePreserving_rigid_symm (p i) (U i))).indicator
            (isOpen_cube d c.S).measurableSet.nullMeasurableSet
        have hip_eq : ∀ l : Fin c.n, ip (c.G l ∘ κ i) h = ip (c.G l) hi := by
          intro l
          unfold ip
          simp only [Function.comp_apply]
          have h1 : ∫ x, (starRingEnd ℂ) (c.G l (κ i x)) * h x =
              ∫ y, (starRingEnd ℂ) (c.G l y) * h ((κ i).symm y) := by
            have hmp : MeasurePreserving ((κ i).symm.toMeasurableEquiv) volume volume :=
              measurePreserving_rigid_symm (p i) (U i)
            have hcomp := hmp.integral_comp'
              (fun x => (starRingEnd ℂ) (c.G l (κ i x)) * h x)
            change ∫ y, (starRingEnd ℂ) (c.G l (κ i ((κ i).symm y))) * h ((κ i).symm y) =
              ∫ x, (starRingEnd ℂ) (c.G l (κ i x)) * h x at hcomp
            simp only [Homeomorph.apply_symm_apply] at hcomp
            exact hcomp.symm
          rw [h1]
          congr 1; ext y
          by_cases hy : y ∈ cube d c.S
          · simp [hi, hy]
          · have hnt : y ∉ tsupport (c.G l) := fun hm => hy (c.K_subset (c.tsupport_G l hm).2)
            have h0 : c.G l y = 0 := by
              by_contra hne
              exact hnt (subset_closure hne)
            simp [hi, hy, h0]
        have hsum_ind : ∑ l : Fin c.n, ‖ip (Gθ (i, l)) h‖ ^ 2 =
            ∑ l : Fin c.n, (c.occ l).indicator (fun _ => ‖ip (c.G l) hi‖ ^ 2) θ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hocc : θ ∈ c.occ l
          · have hfn : Gθ (i, l) = c.G l ∘ κ i := by ext x; simp [Gθ, hocc]
            simp [hfn, hocc, hip_eq l]
          · have hfn : Gθ (i, l) = 0 := by ext x; simp [Gθ, hocc]
            simp [hfn, hocc, ip]
        rw [hsum_ind]
        calc ∑ l : Fin c.n, (c.occ l).indicator (fun _ => ‖ip (c.G l) hi‖ ^ 2) θ
            ≤ ∫ y, (1 - c.ψ y ^ 2) * ‖hi y‖ ^ 2 := c.dom θ hθ hi hhi
          _ = ∫ y in cube d c.S, (1 - c.ψ y ^ 2) * ‖h ((κ i).symm y)‖ ^ 2 := by
              rw [← integral_indicator (isOpen_cube d c.S).measurableSet]
              congr 1; ext y
              by_cases hy : y ∈ cube d c.S <;> simp [hi, hy]
          _ = ∫ x in Q i, (1 - c.ψ (κ i x) ^ 2) * ‖h x‖ ^ 2 := by
              have hcomp := setIntegral_comp_rigid (p i) (U i) (cube d c.S)
                (isOpen_cube d c.S).measurableSet
                (fun y => (1 - c.ψ y ^ 2) * ‖h ((κ i).symm y)‖ ^ 2)
              change ∫ x in Q i, (1 - c.ψ (κ i x) ^ 2) * ‖h ((κ i).symm (κ i x))‖ ^ 2 = _ at hcomp
              simp only [Homeomorph.symm_apply_apply] at hcomp
              exact hcomp.symm
          _ = ∫ x in Q i, (1 - Ψ x ^ 2) * ‖h x‖ ^ 2 := by
              refine setIntegral_congr_fun (hQ_meas i) fun x hx => ?_
              rw [hΨ_in i x hx]; rfl
      have hh_sq : Integrable (fun x => ‖h x‖ ^ 2) := by
        have h1 := hh.integrable_norm_rpow (by simp) (by simp)
        simpa [Real.rpow_two] using h1
      have hg_int : Integrable (fun x => (1 - Ψ x ^ 2) * ‖h x‖ ^ 2) := by
        refine hh_sq.mono'
          ((continuous_const.sub (hΨ_smooth.continuous.pow 2)).aestronglyMeasurable.mul
            hh_sq.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        have h1 : 0 ≤ 1 - Ψ x ^ 2 := by nlinarith [hΨ_nn x, hΨ_le x]
        have h2 : 1 - Ψ x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Ψ x)]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
        nlinarith [sq_nonneg ‖h x‖]
      calc ∑ i : Fin n, ∑ l : Fin c.n, ‖ip (Gθ (i, l)) h‖ ^ 2
          ≤ ∑ i : Fin n, ∫ x in Q i, (1 - Ψ x ^ 2) * ‖h x‖ ^ 2 :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ∫ x in Q_union, (1 - Ψ x ^ 2) * ‖h x‖ ^ 2 :=
            (integral_iUnion_fin hdisjQ hQ_meas hg_int).symm
        _ ≤ ∫ x, (1 - Ψ x ^ 2) * ‖h x‖ ^ 2 := by
            rw [← integral_indicator hQ_union_meas]
            refine integral_mono (hg_int.indicator hQ_union_meas) hg_int fun x => ?_
            by_cases hx : x ∈ Q_union
            · simp [hx]
            · simp only [hx, not_false_eq_true, indicator_of_notMem]
              exact mul_nonneg (by nlinarith [hΨ_nn x, hΨ_le x]) (sq_nonneg _)
    let T : ℝ := ∑ il, mass (Gθ il) + seaDensity d θ * mass Ψ
    let K_val : ℝ := ∑ il, energy (Gθ il) + seaDensity d θ * energy Ψ + seaKinetic d θ * mass Ψ
    refine ⟨T, K_val, ?_, ?_, ?_⟩
    · -- Achieves Ω T K_val
      intro θ'
      have htr := trial_le_rieszMean hd hΩ_open hΩ_ne hΩ_vol_ne_top hGθ_mem
        hΨ_smooth hΨ_compact hΨ_tsupp hGθ_dom θ' θ hθ.1
      have hlin : θ' * T - K_val = ∑ il, (θ' * mass (Gθ il) - energy (Gθ il)) +
          (seaDensity d θ * (θ' * mass Ψ - energy Ψ) - seaKinetic d θ * mass Ψ) := by
        dsimp only [T, K_val]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hlin]
      exact htr
    · -- Energy bound
      change seaEnergy d θ * volume.real Ω - (θ * T - K_val) ≤
        (n : ℝ) * (c.sea θ + c.states θ) + B * I₀
      have hG_states : ∑ il : Fin n × Fin c.n, (θ * mass (Gθ il) - energy (Gθ il)) =
          -((n : ℝ) * c.states θ) := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ i : Fin n, ∑ l : Fin c.n, (θ * mass (Gθ (i, l)) - energy (Gθ (i, l))) =
            -c.states θ := by
          intro i
          unfold Cell.states
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hocc : θ ∈ c.occ l
          · have hfn : Gθ (i, l) = c.G l ∘ κ i := by ext x; simp [Gθ, hocc]
            rw [hfn, mass_comp_rigid, energy_comp_rigid_complex (c.smooth_G l)]
            simp only [hocc, indicator_of_mem]
            ring
          · have hfn : Gθ (i, l) = 0 := by ext x; simp [Gθ, hocc]
            rw [hfn, mass_zero, energy_zero]
            simp only [hocc, not_false_eq_true, indicator_of_notMem]
            ring
        rw [Finset.sum_congr rfl fun i _ => hinner i]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      let f : E d → ℝ := fun x =>
        seaDensity d θ * gradSq Ψ x + seaEnergy d θ * (Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2)
      have hf_int : Integrable f :=
        (hΨ_grad_int.const_mul (seaDensity d θ)).add
          ((hΩ_ind_int.sub hΨ_sq_int).const_mul (seaEnergy d θ))
      have hf_eq : ∫ x, f x = seaDensity d θ * energy Ψ + seaEnergy d θ * (volume.real Ω - mass Ψ) := by
        have hsub_int : Integrable (fun x => Ω.indicator (1 : E d → ℝ) x - Ψ x ^ 2) :=
          hΩ_ind_int.sub hΨ_sq_int
        dsimp only [f]
        rw [integral_add (hΨ_grad_int.const_mul _) (hsub_int.const_mul _),
          integral_const_mul, integral_const_mul, hvol_sub_mass_eq]
        rfl
      have hdiff_eq : seaEnergy d θ * volume.real Ω - (θ * T - K_val) =
          (n : ℝ) * c.states θ + ∫ x, f x := by
        have h1 : θ * ∑ il, mass (Gθ il) - ∑ il, energy (Gθ il) =
            ∑ il, (θ * mass (Gθ il) - energy (Gθ il)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        have h2 : θ * T - K_val = (θ * ∑ il, mass (Gθ il) - ∑ il, energy (Gθ il)) +
            ((θ * seaDensity d θ - seaKinetic d θ) * mass Ψ - seaDensity d θ * energy Ψ) := by
          dsimp only [T, K_val]; ring
        rw [h2, h1, hG_states, ← seaEnergy_eq θ hθ.1.le, hf_eq]
        ring
      have hf_in : ∫ x in Q_union, f x = (n : ℝ) * c.sea θ := by
        rw [integral_iUnion_fin hdisjQ hQ_meas hf_int]
        have hi : ∀ i : Fin n, ∫ x in Q i, f x = c.sea θ := by
          intro i
          have hcongr : ∀ x ∈ Q i, f x = seaDensity d θ * gradSq c.ψ (κ i x) +
              seaEnergy d θ * (c.O.indicator (1 : E d → ℝ) (κ i x) - c.ψ (κ i x) ^ 2) := by
            intro x hx
            dsimp only [f]
            rw [hΨ_grad_in i x hx, hΨ_in i x hx]
            have hind : Ω.indicator (1 : E d → ℝ) x = c.O.indicator (1 : E d → ℝ) (κ i x) := by
              by_cases hO : κ i x ∈ c.O
              · have hΩx : x ∈ Ω := (hΩ_in i x hx).mpr hO
                simp [hO, hΩx]
              · have hΩx : x ∉ Ω := fun h => hO ((hΩ_in i x hx).mp h)
                simp [hO, hΩx]
            rw [hind]; rfl
          rw [setIntegral_congr_fun (hQ_meas i) hcongr]
          exact setIntegral_comp_rigid (p i) (U i) (cube d c.S) (isOpen_cube d c.S).measurableSet
            (fun y => seaDensity d θ * gradSq c.ψ y +
              seaEnergy d θ * (c.O.indicator (1 : E d → ℝ) y - c.ψ y ^ 2))
        rw [Finset.sum_congr rfl fun i _ => hi i]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hf_out : ∫ x in Q_unionᶜ, f x ≤ B * I₀ := by
        have heq_set : ∫ x in Q_unionᶜ, f x = ∫ x in S_out, f x := by
          rw [← integral_indicator hQ_union_meas.compl, ← integral_indicator hS_out_meas]
          congr 1; ext x
          by_cases hxQ : x ∈ Q_union
          · have hxS : x ∉ S_out := fun h => h.2 hxQ
            simp [hxQ, hxS]
          · by_cases hxP : x ∈ P
            · have hxS : x ∈ S_out := ⟨hxP, hxQ⟩
              simp [hxQ, hxS]
            · have hxS : x ∉ S_out := fun h => hxP h.1
              have hxQ' : ∀ i, x ∉ Q i := fun i hi => hxQ (mem_iUnion.mpr ⟨i, hi⟩)
              have hxΩ : x ∉ Ω := fun h => hxP ((hΩ_out x hxQ').mp h)
              have hnt : x ∉ tsupport Ψ := fun h => hxΩ (hΨ_tsupp h)
              have h0 := eq_zero_and_gradSq_eq_zero_of_notMem_tsupport hnt
              simp [f, hxQ, hxS, hxΩ, h0.1, h0.2]
        rw [heq_set]
        have hρ_le_B : seaDensity d θ ≤ B :=
          le_trans (seaDensity_mono (by linarith [hθ.2])) hρ2_le_B
        have hL_le_B : seaEnergy d θ ≤ B :=
          le_trans (seaEnergy_mono (by linarith [hθ.2])) hL2_le_B
        calc ∫ x in S_out, f x
            ≤ ∫ x in S_out, B * (gradSq Ψ₀ x + (1 - Ψ₀ x ^ 2)) := by
              refine setIntegral_mono_on hf_int.integrableOn (hI₀_int.const_mul B) hS_out_meas
                fun x hx => ?_
              have hxQ' : ∀ i, x ∉ Q i := fun i hi => hx.2 (mem_iUnion.mpr ⟨i, hi⟩)
              have hxK : x ∉ K_union := by
                simp only [K_union, mem_iUnion, not_exists]
                exact fun i hi => hxQ' i (hK_sub_Q i hi)
              have hxΩ : x ∈ Ω := (hΩ_out x hxQ').mpr hx.1
              dsimp only [f]
              rw [hΨ_grad_out x hxK, hΨ_out_Q x hxQ']
              simp only [hxΩ, indicator_of_mem, Pi.one_apply]
              have hsq : 0 ≤ 1 - Ψ₀ x ^ 2 := by nlinarith [hΨ₀_nn x, hΨ₀_le x]
              have hm1 := mul_le_mul_of_nonneg_right hρ_le_B (gradSq_nonneg Ψ₀ x)
              have hm2 := mul_le_mul_of_nonneg_right hL_le_B hsq
              linarith
          _ = B * I₀ := integral_const_mul B _
      rw [hdiff_eq, ← integral_add_compl hQ_union_meas hf_int, hf_in]
      linarith
    · -- Trace bound for θ ∈ Ioc 0 1
      change |T - seaDensity d θ * volume.real Ω| ≤ B * ((n : ℝ) + I₀)
      have hG_mass_nn : 0 ≤ ∑ il : Fin n × Fin c.n, mass (Gθ il) :=
        Finset.sum_nonneg fun il _ => mass_nonneg (Gθ il)
      have hG_mass_le : ∑ il : Fin n × Fin c.n, mass (Gθ il) ≤ (n : ℝ) * M_G := by
        rw [Fintype.sum_prod_type]
        calc ∑ i : Fin n, ∑ l : Fin c.n, mass (Gθ (i, l))
            ≤ ∑ _i : Fin n, M_G := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
              by_cases hocc : θ ∈ c.occ l
              · have hfn : Gθ (i, l) = c.G l ∘ κ i := by ext x; simp [Gθ, hocc]
                rw [hfn, mass_comp_rigid]
              · have hfn : Gθ (i, l) = 0 := by ext x; simp [Gθ, hocc]
                rw [hfn, mass_zero]
                exact mass_nonneg (c.G l)
          _ = (n : ℝ) * M_G := by simp [Finset.sum_const, nsmul_eq_mul]
      have hT_sub : T - seaDensity d θ * volume.real Ω =
          (∑ il, mass (Gθ il)) - seaDensity d θ * (volume.real Ω - mass Ψ) := by
        dsimp only [T]; ring
      have hρ_nn : 0 ≤ seaDensity d θ := ENNReal.toReal_nonneg
      have hρ_le : seaDensity d θ ≤ seaDensity d 2 := seaDensity_mono (by linarith [hθ.2])
      have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [hT_sub, abs_le]
      constructor
      · have hprod : seaDensity d θ * (volume.real Ω - mass Ψ) ≤
            seaDensity d 2 * ((n : ℝ) * V_cube + I₀) :=
          mul_le_mul hρ_le hvol_sub_mass.2 hvol_sub_mass.1 hρ2_nn
        have h1 : (seaDensity d 2 * V_cube) * (n : ℝ) ≤ B * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hρ2V_le_B hn_nn
        have h2 : seaDensity d 2 * I₀ ≤ B * I₀ :=
          mul_le_mul_of_nonneg_right hρ2_le_B hI₀_nn
        linarith
      · have hprod : 0 ≤ seaDensity d θ * (volume.real Ω - mass Ψ) :=
          mul_nonneg hρ_nn hvol_sub_mass.1
        have h1 : (n : ℝ) * M_G ≤ B * (n : ℝ) := by
          rw [mul_comm (n : ℝ) M_G]
          exact mul_le_mul_of_nonneg_right hMG_le_B hn_nn
        have h2 : 0 ≤ B * I₀ := mul_nonneg hB_pos.le hI₀_nn
        linarith
  · -- Part 2: τ ∈ Ioc 0 2
    intro τ hτ
    let T : ℝ := seaDensity d τ * mass Ψ
    let K_val : ℝ := seaDensity d τ * energy Ψ + seaKinetic d τ * mass Ψ
    refine ⟨T, K_val, ?_, ?_, ?_⟩
    · -- Achieves Ω T K_val using the empty family Fin 0
      intro θ'
      have htr := trial_le_rieszMean hd hΩ_open hΩ_ne hΩ_vol_ne_top
        (ι := Fin 0) (G := fun l => Fin.elim0 l) (fun l => Fin.elim0 l)
        hΨ_smooth hΨ_compact hΨ_tsupp
        (fun h _ => by
          simp only [Finset.univ_eq_empty, Finset.sum_empty]
          exact integral_nonneg fun x =>
            mul_nonneg (by nlinarith [hΨ_nn x, hΨ_le x]) (sq_nonneg _))
        θ' τ hτ.1
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at htr
      have hlin : θ' * T - K_val =
          seaDensity d τ * (θ' * mass Ψ - energy Ψ) - seaKinetic d τ * mass Ψ := by
        dsimp only [T, K_val]; ring
      rw [hlin]
      exact htr
    · -- Trace bound for τ ∈ Ioc 0 2
      change |T - seaDensity d τ * volume.real Ω| ≤ B * ((n : ℝ) + I₀)
      have hρ_nn : 0 ≤ seaDensity d τ := ENNReal.toReal_nonneg
      have hρ_le : seaDensity d τ ≤ seaDensity d 2 := seaDensity_mono hτ.2
      have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hT_sub : T - seaDensity d τ * volume.real Ω =
          -(seaDensity d τ * (volume.real Ω - mass Ψ)) := by
        dsimp only [T]; ring
      have hprod_nn : 0 ≤ seaDensity d τ * (volume.real Ω - mass Ψ) :=
        mul_nonneg hρ_nn hvol_sub_mass.1
      have hprod_le : seaDensity d τ * (volume.real Ω - mass Ψ) ≤
          seaDensity d 2 * ((n : ℝ) * V_cube + I₀) :=
        mul_le_mul hρ_le hvol_sub_mass.2 hvol_sub_mass.1 hρ2_nn
      have h1 : (seaDensity d 2 * V_cube) * (n : ℝ) ≤ B * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hρ2V_le_B hn_nn
      have h2 : seaDensity d 2 * I₀ ≤ B * I₀ :=
        mul_le_mul_of_nonneg_right hρ2_le_B hI₀_nn
      have h3 : 0 ≤ B * ((n : ℝ) + I₀) := mul_nonneg hB_pos.le (add_nonneg hn_nn hI₀_nn)
      rw [hT_sub, abs_le]
      constructor <;> linarith
    · -- Kinetic energy bound for τ ∈ Ioc 0 2
      change |K_val - seaKinetic d τ * volume.real Ω| ≤ B * ((n : ℝ) + I₀)
      have hρ_nn : 0 ≤ seaDensity d τ := ENNReal.toReal_nonneg
      have hρ_le : seaDensity d τ ≤ seaDensity d 2 := seaDensity_mono hτ.2
      have ht_nn : 0 ≤ seaKinetic d τ := seaKinetic_nonneg d τ
      have ht_le : seaKinetic d τ ≤ seaKinetic d 2 := seaKinetic_mono hτ.2
      have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hK_sub : K_val - seaKinetic d τ * volume.real Ω =
          seaDensity d τ * energy Ψ - seaKinetic d τ * (volume.real Ω - mass Ψ) := by
        dsimp only [K_val]; ring
      have he_nn : 0 ≤ seaDensity d τ * energy Ψ := mul_nonneg hρ_nn henergy_Ψ.1
      have he_le : seaDensity d τ * energy Ψ ≤ seaDensity d 2 * ((n : ℝ) * C_grad + I₀) :=
        mul_le_mul hρ_le henergy_Ψ.2 henergy_Ψ.1 hρ2_nn
      have hv_nn : 0 ≤ seaKinetic d τ * (volume.real Ω - mass Ψ) :=
        mul_nonneg ht_nn hvol_sub_mass.1
      have hv_le : seaKinetic d τ * (volume.real Ω - mass Ψ) ≤
          seaKinetic d 2 * ((n : ℝ) * V_cube + I₀) :=
        mul_le_mul ht_le hvol_sub_mass.2 hvol_sub_mass.1 ht2_nn
      have h1 : (seaDensity d 2 * C_grad) * (n : ℝ) ≤ B * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hρ2C_le_B hn_nn
      have h2 : seaDensity d 2 * I₀ ≤ B * I₀ :=
        mul_le_mul_of_nonneg_right hρ2_le_B hI₀_nn
      have h3 : (seaKinetic d 2 * V_cube) * (n : ℝ) ≤ B * (n : ℝ) :=
        mul_le_mul_of_nonneg_right ht2V_le_B hn_nn
      have h4 : seaKinetic d 2 * I₀ ≤ B * I₀ :=
        mul_le_mul_of_nonneg_right ht2_le_B hI₀_nn
      rw [hK_sub, abs_le]
      constructor <;> linarith

end OptimalBalls

end
