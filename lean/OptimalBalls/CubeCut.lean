-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.CellPos
public import OptimalBalls.Local

/-! # Lemma 3.4 of the paper: completing a localized state to a cell -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- The product cut-off that is `0` at distance at most `w` from the boundary of the cube `(-S,S)^d` (and outside),
and `1` at distance at least `2w`. -/
def cutEta (S w : ℝ) (x : E d) : ℝ :=
  ∏ i, (Real.smoothTransition ((S - x i) / w - 1) * Real.smoothTransition ((S + x i) / w - 1))

/-- The function `φ = sin(π/2 η)` of Lemma 3.4. -/
def cut (S w : ℝ) (x : E d) : ℝ := Real.sin (Real.pi / 2 * cutEta S w x)

/-- The cut-off in the cube with center `p`, axes `U e_i` and half side `S`. -/
def cutAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (S w : ℝ) (y : E d) : ℝ := cut S w (U.symm (y - p))

/-- The states of the family `v` that are occupied at the energy `θ`; the others are replaced by `0`. -/
def occFam {N : ℕ} (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ) (θ : ℝ) : Fin N → E d → ℂ :=
  fun k => (occ k).indicator (fun _ => v k) θ

/-! ### Auxiliary coordinate, calculus and measure helpers -/

private lemma single_apply_eq (i : Fin d) : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
  simp

private lemma single_apply_ne {i j : Fin d} (h : j ≠ i) : (EuclideanSpace.single i (1 : ℝ)) j = 0 := by
  simp [h, h.symm]

private lemma inner_eq_sum (x y : E d) : inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma norm_sq_eq_sum (x : E d) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma abs_coord_le_norm (x : E d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have h1 : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  nlinarith [norm_nonneg x, abs_nonneg (x i), sq_abs (x i)]

private lemma norm_single_one (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

private lemma inner_single_one (x : E d) (i : Fin d) :
    inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i := by
  rw [inner_eq_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma single_ne_of_ne {i j : Fin d} (h : i ≠ j) :
    EuclideanSpace.single i (1 : ℝ) ≠ EuclideanSpace.single j (1 : ℝ) := by
  intro heq
  have h0 := congrArg (fun x : E d => x i) heq
  simp [h] at h0

private lemma single_ne_neg_of_ne {i j : Fin d} (h : i ≠ j) :
    EuclideanSpace.single i (1 : ℝ) ≠ -EuclideanSpace.single j (1 : ℝ) := by
  intro heq
  have h0 := congrArg (fun x : E d => x i) heq
  simp [h] at h0

private lemma norm_le_of_coord_le {R : ℝ} (hR : 0 ≤ R) {x : E d} (hx : ∀ i, |x i| ≤ R) :
    ‖x‖ ≤ Real.sqrt d * R := by
  have h1 : ‖x‖ ^ 2 ≤ (Real.sqrt d * R) ^ 2 := by
    rw [norm_sq_eq_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, x i ^ 2
        ≤ ∑ _i : Fin d, R ^ 2 := Finset.sum_le_sum fun i _ => by
          have hi := hx i
          rw [← sq_abs (x i)]
          nlinarith [abs_nonneg (x i)]
      _ = (d : ℝ) * R ^ 2 := by simp
  nlinarith [norm_nonneg x, mul_nonneg (Real.sqrt_nonneg d) hR]

private def coordCLM (i : Fin d) : E d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
    1 (fun x => by
      change ‖x i‖ ≤ 1 * ‖x‖
      rw [Real.norm_eq_abs, one_mul]
      exact abs_coord_le_norm x i)

private lemma coordCLM_apply (i : Fin d) (x : E d) : coordCLM i x = x i := rfl

private lemma contDiff_coord (i : Fin d) : ContDiff ℝ ∞ (fun x : E d => x i) :=
  (coordCLM i).contDiff

private lemma continuous_coord (i : Fin d) : Continuous (fun x : E d => x i) :=
  (coordCLM i).continuous

private lemma contDiff_finset_prod {ι : Type*} {s : Finset ι} {f : ι → E d → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℝ)))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_finset_sum {ι : Type*} {s : Finset ι} {f : ι → E d → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (0 : ℝ)))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_one_of_mem_Icc {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_le_one₀ (h1 a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma pd_eq_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E d → F} {x : E d} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    pd i u x = deriv (fun t : ℝ => u (x + t • EuclideanSpace.single i 1)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    simpa [one_smul] using h0
  have hγ0 : x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp
  have hu' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
    rw [hγ0]
    exact hu.hasFDerivAt
  have h2 := hu'.comp_hasDerivAt (0 : ℝ) h1
  exact h2.deriv.symm

private lemma hasDerivAt_along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E d → F} {x : E d} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    HasDerivAt (fun t : ℝ => u (x + t • EuclideanSpace.single i 1)) (pd i u x) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
    simpa [one_smul] using h0
  have hγ0 : x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp
  have hu' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
    rw [hγ0]
    exact hu.hasFDerivAt
  exact hu'.comp_hasDerivAt (0 : ℝ) h1

private lemma pd_mul_real {f g : E d → ℝ} {x : E d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  have hfg : DifferentiableAt ℝ (fun y => f y * g y) x := hf.mul hg
  have h : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1) * g (x + t • EuclideanSpace.single i 1))
      (pd i f x * g (x + (0 : ℝ) • EuclideanSpace.single i 1) +
        f (x + (0 : ℝ) • EuclideanSpace.single i 1) * pd i g x) 0 :=
    (hasDerivAt_along hf i).mul (hasDerivAt_along hg i)
  have h0 : x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp
  rw [pd_eq_deriv hfg i, h.deriv, h0]

private lemma pd_sq_real {f : E d → ℝ} {x : E d} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    pd i (fun y => f y ^ 2) x = 2 * f x * pd i f x := by
  have heq : (fun y => f y ^ 2) = fun y => f y * f y := by ext y; ring
  rw [heq, pd_mul_real hf hf i]
  ring

private lemma pd_re {u : E d → ℂ} {x : E d} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    pd i (fun y => (u y).re) x = (pd i u x).re := by
  have h1 : HasFDerivAt (fun y => Complex.reCLM (u y)) (Complex.reCLM.comp (fderiv ℝ u x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hu.hasFDerivAt
  change fderiv ℝ (fun y => Complex.reCLM (u y)) x (EuclideanSpace.single i 1) = (pd i u x).re
  rw [h1.fderiv]
  rfl

private lemma pd_im {u : E d → ℂ} {x : E d} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    pd i (fun y => (u y).im) x = (pd i u x).im := by
  have h1 : HasFDerivAt (fun y => Complex.imCLM (u y)) (Complex.imCLM.comp (fderiv ℝ u x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hu.hasFDerivAt
  change fderiv ℝ (fun y => Complex.imCLM (u y)) x (EuclideanSpace.single i 1) = (pd i u x).im
  rw [h1.fderiv]
  rfl

private lemma pd_norm_sq_complex {u : E d → ℂ} {x : E d} (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    pd i (fun y => ‖u y‖ ^ 2) x = 2 * (u x).re * (pd i u x).re + 2 * (u x).im * (pd i u x).im := by
  have heq : (fun y => ‖u y‖ ^ 2) = fun y => (u y).re ^ 2 + (u y).im ^ 2 := by
    ext y; exact complex_norm_sq_eq (u y)
  have hre : DifferentiableAt ℝ (fun y => (u y).re) x := Complex.reCLM.differentiableAt.comp x hu
  have him : DifferentiableAt ℝ (fun y => (u y).im) x := Complex.imCLM.differentiableAt.comp x hu
  have hre2 : DifferentiableAt ℝ (fun y => (u y).re ^ 2) x := hre.pow 2
  have him2 : DifferentiableAt ℝ (fun y => (u y).im ^ 2) x := him.pow 2
  rw [heq]
  have hadd : pd i (fun y => (u y).re ^ 2 + (u y).im ^ 2) x =
      pd i (fun y => (u y).re ^ 2) x + pd i (fun y => (u y).im ^ 2) x := by
    have hsum : DifferentiableAt ℝ (fun y => (u y).re ^ 2 + (u y).im ^ 2) x := hre2.add him2
    have h : HasDerivAt (fun t : ℝ => (u (x + t • EuclideanSpace.single i 1)).re ^ 2 +
          (u (x + t • EuclideanSpace.single i 1)).im ^ 2)
        (pd i (fun y => (u y).re ^ 2) x + pd i (fun y => (u y).im ^ 2) x) 0 :=
      (hasDerivAt_along hre2 i).add (hasDerivAt_along him2 i)
    rw [pd_eq_deriv hsum i, h.deriv]
  rw [hadd, pd_sq_real hre i, pd_sq_real him i, pd_re hu i, pd_im hu i]

private lemma pd_real_mul_complex {φ : E d → ℝ} {u : E d → ℂ} {x : E d}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) (i : Fin d) :
    pd i (fun y => (φ y : ℂ) * u y) x = ((pd i φ x : ℝ) : ℂ) * u x + (φ x : ℂ) * pd i u x := by
  have hφc : DifferentiableAt ℝ (fun y => (φ y : ℂ)) x := Complex.ofRealCLM.differentiableAt.comp x hφ
  have hφu : DifferentiableAt ℝ (fun y => (φ y : ℂ) * u y) x := hφc.mul hu
  have h1 : HasDerivAt (fun t : ℝ => (φ (x + t • EuclideanSpace.single i 1) : ℂ))
      ((pd i φ x : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_along hφ i)
  have h2 := hasDerivAt_along hu i
  have hmul : HasDerivAt (fun t : ℝ => (φ (x + t • EuclideanSpace.single i 1) : ℂ) * u (x + t • EuclideanSpace.single i 1))
      (((pd i φ x : ℝ) : ℂ) * u (x + (0 : ℝ) • EuclideanSpace.single i 1) +
        (φ (x + (0 : ℝ) • EuclideanSpace.single i 1) : ℂ) * pd i u x) 0 :=
    h1.mul h2
  have h0 : x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp
  rw [pd_eq_deriv hφu i, hmul.deriv, h0]

private lemma gradSq_real_mul_complex {φ : E d → ℝ} {u : E d → ℂ} {x : E d}
    (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    gradSq (fun y => (φ y : ℂ) * u y) x =
      φ x ^ 2 * gradSq u x
        + 1 / 2 * (∑ i, pd i (fun y => φ y ^ 2) x * pd i (fun y => ‖u y‖ ^ 2) x)
        + gradSq φ x * ‖u x‖ ^ 2 := by
  unfold gradSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_real_mul_complex hφ hu i, pd_sq_real hφ i, pd_norm_sq_complex hu i,
    complex_norm_sq_eq, complex_norm_sq_eq (pd i u x), complex_norm_sq_eq (u x)]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Real.norm_eq_abs, sq_abs]
  ring

private lemma pd_finset_sum {ι : Type*} (s : Finset ι) {f : ι → E d → ℝ} {x : E d}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin d) :
    pd i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pd i (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pd]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_diff : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
    have hs_diff : DifferentiableAt ℝ (fun y => ∑ k ∈ s, f k y) x := by
      have h : ∀ k ∈ s, DifferentiableAt ℝ (f k) x := fun k hk => hf k (Finset.mem_insert_of_mem hk)
      exact DifferentiableAt.fun_sum h
    have hsum_diff : DifferentiableAt ℝ (fun y => f a y + ∑ k ∈ s, f k y) x := ha_diff.add hs_diff
    have hadd : HasDerivAt (fun t : ℝ => f a (x + t • EuclideanSpace.single i 1) +
          ∑ k ∈ s, f k (x + t • EuclideanSpace.single i 1))
        (pd i (f a) x + pd i (fun y => ∑ k ∈ s, f k y) x) 0 :=
      (hasDerivAt_along ha_diff i).add (hasDerivAt_along hs_diff i)
    rw [pd_eq_deriv hsum_diff i, hadd.deriv, ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

private lemma continuous_pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E d → F} (hu : ContDiff ℝ ∞ u) (i : Fin d) : Continuous (pd i u) :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma continuous_gradSq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E d → F} (hu : ContDiff ℝ ∞ u) : Continuous (gradSq u) :=
  continuous_finsetSum _ fun i _ => ((continuous_pd hu i).norm).pow 2

private lemma contDiff_norm_sq_complex {u : E d → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => ‖u x‖ ^ 2) := by
  have heq : (fun x => ‖u x‖ ^ 2) = fun x => (Complex.reCLM (u x)) ^ 2 + (Complex.imCLM (u x)) ^ 2 := by
    ext x; exact complex_norm_sq_eq (u x)
  rw [heq]
  exact ((Complex.reCLM.contDiff.comp hu).pow 2).add ((Complex.imCLM.contDiff.comp hu).pow 2)

private lemma hasCompactSupport_of_vanish {F : Type*} [Zero F] {K : Set (E d)} (hK : IsCompact K)
    {g : E d → F} (hg : ∀ x, x ∉ K → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
    by_contra hxK
    exact hx (hg x hxK)

private lemma pd_eq_zero_of_not_mem_tsupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E d → F} {x : E d} (hx : x ∉ tsupport u) (i : Fin d) : pd i u x = 0 := by
  have hev : u =ᶠ[𝓝 x] (fun _ => (0 : F)) :=
    Filter.eventually_of_mem ((isClosed_tsupport u).isOpen_compl.mem_nhds hx) fun y hy => by
      by_contra hne
      exact hy (subset_tsupport u hne)
  unfold pd
  rw [hev.fderiv_eq]
  simp

private lemma isOpen_cube (S : ℝ) : IsOpen (cube d S) := by
  have heq : cube d S = ⋂ i : Fin d, {x : E d | |x i| < S} := by ext x; simp [cube]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_abs.comp (continuous_coord i)) continuous_const

private lemma isOpen_halfSpace [NeZero d] : IsOpen (halfSpace d) :=
  isOpen_lt (continuous_coord 0) continuous_const

private def closedCube (d : ℕ) (S : ℝ) : Set (E d) := {x | ∀ i, |x i| ≤ S}

private lemma isCompact_closedCube (S : ℝ) : IsCompact (closedCube d S) := by
  have hclosed : IsClosed (closedCube d S) := by
    have heq : closedCube d S = ⋂ i : Fin d, {x : E d | |x i| ≤ S} := by ext x; simp [closedCube]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le (continuous_abs.comp (continuous_coord i)) continuous_const
  have hsub : closedCube d S ⊆ Metric.closedBall (0 : E d) (Real.sqrt d * max S 0) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_coord_le (le_max_right S 0) fun i => (hx i).trans (le_max_left S 0)
  exact (isCompact_closedBall (0 : E d) (Real.sqrt d * max S 0)).of_isClosed_subset hclosed hsub

private lemma cube_subset_closedCube (S : ℝ) : cube d S ⊆ closedCube d S :=
  fun _ hx i => le_of_lt (hx i)

private lemma volume_cube_lt_top (S : ℝ) : volume (cube d S) < ⊤ :=
  lt_of_le_of_lt (measure_mono (cube_subset_closedCube S)) (isCompact_closedCube S).measure_lt_top

private lemma measureReal_biUnion_finset_le {ι : Type*} (s : Finset ι) (A : ι → Set (E d))
    (hfin : ∀ j ∈ s, volume (A j) ≠ ⊤) :
    volume.real (⋃ j ∈ s, A j) ≤ ∑ j ∈ s, volume.real (A j) := by
  change (volume (⋃ j ∈ s, A j)).toReal ≤ ∑ j ∈ s, (volume (A j)).toReal
  rw [← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) (measure_biUnion_finset_le s A)

/-! ### The occupied states: `isBessel_occFam` -/

theorem isBessel_occFam {Ω : Set (E d)} {N : ℕ} {v : Fin N → E d → ℂ} (hv : IsBessel Ω v) (occ : Fin N → Set ℝ)
    (θ : ℝ) : IsBessel Ω (occFam v occ θ) := by
  refine ⟨fun l => ?_, fun h hh => ?_⟩
  · by_cases hl : θ ∈ occ l
    · simp [occFam, hl, hv.mem l]
    · simp [occFam, hl, Submodule.zero_mem]
  · refine (Finset.sum_le_sum fun l _ => ?_).trans (hv.bessel h hh)
    by_cases hl : θ ∈ occ l
    · simp [occFam, hl]
    · simp [occFam, hl, ip]

/-! ### Properties of `cutEta`, `cut` and `cutChi` -/

private def cutFactor (S w t : ℝ) : ℝ :=
  Real.smoothTransition ((S - t) / w - 1) * Real.smoothTransition ((S + t) / w - 1)

private def cutChi (S w : ℝ) (x : E d) : ℝ := Real.cos (Real.pi / 2 * cutEta S w x)

private lemma contDiff_cutEta (S w : ℝ) : ContDiff ℝ ∞ (cutEta S w : E d → ℝ) := by
  unfold cutEta
  refine contDiff_finset_prod fun i _ => ?_
  have h1 : ContDiff ℝ ∞ (fun x : E d => Real.smoothTransition ((S - x i) / w - 1)) :=
    Real.smoothTransition.contDiff.comp (((contDiff_const.sub (contDiff_coord i)).div_const w).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun x : E d => Real.smoothTransition ((S + x i) / w - 1)) :=
    Real.smoothTransition.contDiff.comp (((contDiff_const.add (contDiff_coord i)).div_const w).sub contDiff_const)
  exact h1.mul h2

private lemma cutEta_nonneg (S w : ℝ) (x : E d) : 0 ≤ cutEta S w x :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma cutEta_le_one (S w : ℝ) (x : E d) : cutEta S w x ≤ 1 :=
  finset_prod_le_one_of_mem_Icc Finset.univ
    (fun _ _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (fun _ _ => mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _))

private lemma cutEta_eq_zero {S w : ℝ} (hw : 0 < w) {x : E d} (hx : x ∉ cube d (S - w)) :
    cutEta S w x = 0 := by
  have hex : ∃ i, S - w ≤ |x i| := by
    by_contra h
    apply hx
    intro i
    by_contra hi
    exact h ⟨i, le_of_not_gt hi⟩
  obtain ⟨i, hi⟩ := hex
  unfold cutEta
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases le_abs.mp hi with h1 | h2
  · have hle : (S - x i) / w - 1 ≤ 0 := by
      have : (S - x i) / w ≤ 1 := (div_le_one hw).mpr (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]
  · have hle : (S + x i) / w - 1 ≤ 0 := by
      have : (S + x i) / w ≤ 1 := (div_le_one hw).mpr (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

private lemma cutEta_eq_one {S w : ℝ} (hw : 0 < w) {x : E d} (hx : x ∈ cube d (S - 2 * w)) :
    cutEta S w x = 1 := by
  unfold cutEta
  refine Finset.prod_eq_one fun i _ => ?_
  have hi := abs_lt.mp (hx i)
  have h1 : 1 ≤ (S - x i) / w - 1 := by
    have : 2 ≤ (S - x i) / w := (le_div_iff₀ hw).mpr (by linarith)
    linarith
  have h2 : 1 ≤ (S + x i) / w - 1 := by
    have : 2 ≤ (S + x i) / w := (le_div_iff₀ hw).mpr (by linarith)
    linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma contDiff_cutChi (S w : ℝ) : ContDiff ℝ ∞ (cutChi S w : E d → ℝ) :=
  Real.contDiff_cos.comp (contDiff_const.mul (contDiff_cutEta S w))

private lemma cutChi_nonneg (S w : ℝ) (x : E d) : 0 ≤ cutChi S w x := by
  unfold cutChi
  apply Real.cos_nonneg_of_mem_Icc
  have h0 := cutEta_nonneg S w x
  have h1 := cutEta_le_one S w x
  have hpi := Real.pi_pos
  constructor <;> nlinarith

private lemma cutChi_le_one (S w : ℝ) (x : E d) : cutChi S w x ≤ 1 :=
  Real.cos_le_one _

private lemma cut_sq_add_cutChi_sq (S w : ℝ) (x : E d) : cut S w x ^ 2 + cutChi S w x ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

private lemma cutChi_eq_one {S w : ℝ} (hw : 0 < w) {x : E d} (hx : x ∉ cube d (S - w)) :
    cutChi S w x = 1 := by
  simp [cutChi, cutEta_eq_zero hw hx]

private lemma cutChi_eq_zero {S w : ℝ} (hw : 0 < w) {x : E d} (hx : x ∈ cube d (S - 2 * w)) :
    cutChi S w x = 0 := by
  simp [cutChi, cutEta_eq_one hw hx, Real.cos_pi_div_two]

/-! ### The cut-off function: `cut_props` -/

theorem cut_props {S w : ℝ} (hw : 0 < w) : ContDiff ℝ ∞ (cut S w : E d → ℝ) ∧ (∀ x : E d, 0 ≤ cut S w x) ∧
    (∀ x : E d, cut S w x ≤ 1) ∧ (∀ x : E d, x ∉ cube d (S - w) → cut S w x = 0) ∧
    (∀ x : E d, x ∈ cube d (S - 2 * w) → cut S w x = 1) := by
  refine ⟨Real.contDiff_sin.comp (contDiff_const.mul (contDiff_cutEta S w)),
    fun x => ?_, fun x => Real.sin_le_one _, fun x hx => ?_, fun x hx => ?_⟩
  · unfold cut
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (by positivity) (cutEta_nonneg S w x)
    · have h1 := cutEta_le_one S w x
      have hpi := Real.pi_pos
      nlinarith
  · simp [cut, cutEta_eq_zero hw hx]
  · simp [cut, cutEta_eq_one hw hx, Real.sin_pi_div_two]

/-! ### Gradient bounds for `cutEta`, `cut` and `cutChi` -/

private lemma smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  have hcd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (deriv Real.smoothTransition) := hcd.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun t => ?_⟩
  by_cases ht0 : t < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs => Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [hev.deriv_eq]
    simp only [deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_right M 1)
  · by_cases ht1 : 1 < t
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs => Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [hev.deriv_eq]
      simp only [deriv_const, abs_zero]
      exact le_trans zero_le_one (le_max_right M 1)
    · have ht : t ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp ht0, not_lt.mp ht1⟩
      have hMt : |deriv Real.smoothTransition t| ≤ M := by
        simpa [Real.norm_eq_abs] using hM t ht
      exact hMt.trans (le_max_left M 1)

private lemma pd_cutEta_bound {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) (hM0 : 0 < M)
    {S w : ℝ} (hw : 0 < w) (x : E d) (i : Fin d) :
    |pd i (cutEta S w) x| ≤ 2 * M / w := by
  have hst_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hst : Differentiable ℝ Real.smoothTransition := hst_cd.differentiable (by simp)
  have hfac_deriv : ∀ t : ℝ, HasDerivAt (cutFactor S w)
      (deriv Real.smoothTransition ((S - t) / w - 1) * (-1 / w) * Real.smoothTransition ((S + t) / w - 1)
        + Real.smoothTransition ((S - t) / w - 1) * (deriv Real.smoothTransition ((S + t) / w - 1) * (1 / w))) t := by
    intro t
    have h1 : HasDerivAt (fun s => (S - s) / w - 1) (-1 / w) t := by
      have h0 : HasDerivAt (fun s => (S - s) / w - 1) ((0 - 1) / w) t :=
        (((hasDerivAt_const t S).sub (hasDerivAt_id t)).div_const w).sub_const 1
      convert h0 using 1
      ring
    have h2 : HasDerivAt (fun s => (S + s) / w - 1) (1 / w) t := by
      have h0 : HasDerivAt (fun s => (S + s) / w - 1) ((0 + 1) / w) t :=
        (((hasDerivAt_const t S).add (hasDerivAt_id t)).div_const w).sub_const 1
      convert h0 using 1
      ring
    have h1' := (hst _).hasDerivAt.comp t h1
    have h2' := (hst _).hasDerivAt.comp t h2
    exact h1'.mul h2'
  let P : ℝ := ∏ j ∈ Finset.univ.erase i, cutFactor S w (x j)
  have hγ_eq : (fun t : ℝ => cutEta S w (x + t • EuclideanSpace.single i 1)) =
      fun t : ℝ => cutFactor S w (x i + t) * P := by
    ext t
    unfold cutEta
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [cutFactor]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [cutFactor, hji]
  have hη_diff : DifferentiableAt ℝ (cutEta S w) x :=
    ((contDiff_cutEta S w).differentiable (by simp)).differentiableAt
  have hshift : HasDerivAt (fun t : ℝ => x i + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
  have hcomp : HasDerivAt (fun t : ℝ => cutFactor S w (x i + t) * P)
      ((deriv Real.smoothTransition ((S - x i) / w - 1) * (-1 / w) * Real.smoothTransition ((S + x i) / w - 1)
        + Real.smoothTransition ((S - x i) / w - 1) * (deriv Real.smoothTransition ((S + x i) / w - 1) * (1 / w))) * P) 0 := by
    have h0 : x i + (0 : ℝ) = x i := add_zero (x i)
    have hf0 := hfac_deriv (x i)
    rw [← h0] at hf0
    have hc := hf0.comp (0 : ℝ) hshift
    rw [h0, mul_one] at hc
    exact hc.mul_const P
  rw [pd_eq_deriv hη_diff i, hγ_eq, hcomp.deriv]
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hP1 : P ≤ 1 := finset_prod_le_one_of_mem_Icc (Finset.univ.erase i)
    (fun _ _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (fun _ _ => mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _))
  have hPabs : |P| ≤ 1 := by rw [abs_of_nonneg hP0]; exact hP1
  have hb1 : |Real.smoothTransition ((S + x i) / w - 1)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hb2 : |Real.smoothTransition ((S - x i) / w - 1)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hd1 : |deriv Real.smoothTransition ((S - x i) / w - 1)| ≤ M := hM _
  have hd2 : |deriv Real.smoothTransition ((S + x i) / w - 1)| ≤ M := hM _
  have hwabs1 : |-1 / w| = 1 / w := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos hw]
  have hwabs2 : |1 / w| = 1 / w := by
    rw [abs_div, abs_one, abs_of_pos hw]
  rw [abs_mul]
  have hsum :
      |deriv Real.smoothTransition ((S - x i) / w - 1) * (-1 / w) * Real.smoothTransition ((S + x i) / w - 1)
        + Real.smoothTransition ((S - x i) / w - 1) * (deriv Real.smoothTransition ((S + x i) / w - 1) * (1 / w))|
        ≤ 2 * M / w := by
    calc _ ≤ |deriv Real.smoothTransition ((S - x i) / w - 1) * (-1 / w) * Real.smoothTransition ((S + x i) / w - 1)|
            + |Real.smoothTransition ((S - x i) / w - 1) * (deriv Real.smoothTransition ((S + x i) / w - 1) * (1 / w))| :=
          abs_add_le _ _
      _ = |deriv Real.smoothTransition ((S - x i) / w - 1)| * (1 / w) * |Real.smoothTransition ((S + x i) / w - 1)|
            + |Real.smoothTransition ((S - x i) / w - 1)| * (|deriv Real.smoothTransition ((S + x i) / w - 1)| * (1 / w)) := by
          simp only [abs_mul, hwabs1, hwabs2]
      _ ≤ M * (1 / w) * 1 + 1 * (M * (1 / w)) := by
          have hw' : 0 ≤ 1 / w := by positivity
          gcongr
      _ = 2 * M / w := by ring
  calc _ ≤ (2 * M / w) * 1 := mul_le_mul hsum hPabs (abs_nonneg _) (by positivity)
    _ = 2 * M / w := mul_one _

private lemma gradSq_cutEta_zero_of_mem {S w : ℝ} (hw : 0 < w) {x : E d} (hx : x ∈ cube d (S - 2 * w)) :
    gradSq (cutEta S w) x = 0 := by
  have hev : cutEta S w =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem ((isOpen_cube (S - 2 * w)).mem_nhds hx) fun y hy => cutEta_eq_one hw hy
  have hf : fderiv ℝ (cutEta S w) x = 0 := by rw [hev.fderiv_eq]; simp
  unfold gradSq pd
  simp [hf]

private lemma gradSq_cutEta_zero_of_not_mem {S w : ℝ} (hw : 0 < w) {x : E d} (hx : x ∉ cube d (S - w)) :
    gradSq (cutEta S w) x = 0 := by
  have hmin : IsLocalMin (cutEta S w) x := by
    refine Filter.Eventually.of_forall fun y => ?_
    rw [cutEta_eq_zero hw hx]
    exact cutEta_nonneg S w y
  have hf : fderiv ℝ (cutEta S w) x = 0 := hmin.fderiv_eq_zero
  unfold gradSq pd
  simp [hf]

private lemma pd_cut_eq (S w : ℝ) (x : E d) (i : Fin d) :
    pd i (cut S w) x = Real.cos (Real.pi / 2 * cutEta S w x) * (Real.pi / 2 * pd i (cutEta S w) x) := by
  have hη_diff : DifferentiableAt ℝ (cutEta S w) x :=
    ((contDiff_cutEta S w).differentiable (by simp)).differentiableAt
  have hφ_diff : DifferentiableAt ℝ (cut S w) x :=
    ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_cutEta S w))).differentiable (by simp)).differentiableAt
  have h1 := (hasDerivAt_along hη_diff i).const_mul (Real.pi / 2)
  have h0 : x + (0 : ℝ) • EuclideanSpace.single i 1 = x := by simp
  have hsin := Real.hasDerivAt_sin (Real.pi / 2 * cutEta S w (x + (0 : ℝ) • EuclideanSpace.single i 1))
  have hc := hsin.comp (0 : ℝ) h1
  rw [pd_eq_deriv hφ_diff i]
  change deriv (Real.sin ∘ fun t : ℝ => Real.pi / 2 * cutEta S w (x + t • EuclideanSpace.single i 1)) 0 = _
  rw [hc.deriv, h0]

private lemma pd_cutChi_eq (S w : ℝ) (x : E d) (i : Fin d) :
    pd i (cutChi S w) x = -Real.sin (Real.pi / 2 * cutEta S w x) * (Real.pi / 2 * pd i (cutEta S w) x) := by
  have hη_diff : DifferentiableAt ℝ (cutEta S w) x :=
    ((contDiff_cutEta S w).differentiable (by simp)).differentiableAt
  have hχ_diff : DifferentiableAt ℝ (cutChi S w) x :=
    ((contDiff_cutChi S w).differentiable (by simp)).differentiableAt
  have h1 := (hasDerivAt_along hη_diff i).const_mul (Real.pi / 2)
  have h0 : x + (0 : ℝ) • EuclideanSpace.single i 1 = x := by simp
  have hcos := Real.hasDerivAt_cos (Real.pi / 2 * cutEta S w (x + (0 : ℝ) • EuclideanSpace.single i 1))
  have hc := hcos.comp (0 : ℝ) h1
  rw [pd_eq_deriv hχ_diff i]
  change deriv (Real.cos ∘ fun t : ℝ => Real.pi / 2 * cutEta S w (x + t • EuclideanSpace.single i 1)) 0 = _
  rw [hc.deriv, h0]

private lemma gradSq_cut_le_gradSq_cutEta (S w : ℝ) (x : E d) :
    gradSq (cut S w) x ≤ (Real.pi / 2) ^ 2 * gradSq (cutEta S w) x := by
  unfold gradSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pd_cut_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hcos : Real.cos (Real.pi / 2 * cutEta S w x) ^ 2 ≤ 1 := by
    have := Real.abs_cos_le_one (Real.pi / 2 * cutEta S w x)
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.cos (Real.pi / 2 * cutEta S w x))]
  have hnonneg : 0 ≤ (Real.pi / 2 * pd i (cutEta S w) x) ^ 2 := sq_nonneg _
  calc (Real.cos (Real.pi / 2 * cutEta S w x) * (Real.pi / 2 * pd i (cutEta S w) x)) ^ 2
      = Real.cos (Real.pi / 2 * cutEta S w x) ^ 2 * (Real.pi / 2 * pd i (cutEta S w) x) ^ 2 := by ring
    _ ≤ 1 * (Real.pi / 2 * pd i (cutEta S w) x) ^ 2 := mul_le_mul_of_nonneg_right hcos hnonneg
    _ = (Real.pi / 2) ^ 2 * pd i (cutEta S w) x ^ 2 := by ring

private lemma gradSq_cutChi_le_gradSq_cutEta (S w : ℝ) (x : E d) :
    gradSq (cutChi S w) x ≤ (Real.pi / 2) ^ 2 * gradSq (cutEta S w) x := by
  unfold gradSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pd_cutChi_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsin : Real.sin (Real.pi / 2 * cutEta S w x) ^ 2 ≤ 1 := by
    have := Real.abs_sin_le_one (Real.pi / 2 * cutEta S w x)
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.sin (Real.pi / 2 * cutEta S w x))]
  have hnonneg : 0 ≤ (Real.pi / 2 * pd i (cutEta S w) x) ^ 2 := sq_nonneg _
  calc (-Real.sin (Real.pi / 2 * cutEta S w x) * (Real.pi / 2 * pd i (cutEta S w) x)) ^ 2
      = Real.sin (Real.pi / 2 * cutEta S w x) ^ 2 * (Real.pi / 2 * pd i (cutEta S w) x) ^ 2 := by ring
    _ ≤ 1 * (Real.pi / 2 * pd i (cutEta S w) x) ^ 2 := mul_le_mul_of_nonneg_right hsin hnonneg
    _ = (Real.pi / 2) ^ 2 * pd i (cutEta S w) x ^ 2 := by ring

private lemma gradSq_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E d → F) (x : E d) : 0 ≤ gradSq u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma cutChi_grad (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ S w : ℝ, 0 < w → ∀ x : E d,
    gradSq (cutChi S w) x ≤ C / w ^ 2 ∧
    (x ∈ cube d (S - 2 * w) → gradSq (cutChi S w) x = 0) ∧
    (x ∉ cube d (S - w) → gradSq (cutChi S w) x = 0) := by
  obtain ⟨M, hM0, hM⟩ := smoothTransition_deriv_bound
  refine ⟨(Real.pi ^ 2 * (d : ℝ) + 1) * M ^ 2, by positivity, fun S w hw x => ⟨?_, fun hx => ?_, fun hx => ?_⟩⟩
  · have hη : gradSq (cutEta S w) x ≤ (d : ℝ) * (2 * M / w) ^ 2 := by
      unfold gradSq
      calc ∑ i : Fin d, ‖pd i (cutEta S w) x‖ ^ 2
          ≤ ∑ _i : Fin d, (2 * M / w) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            have hi := pd_cutEta_bound (S := S) hM hM0 hw x i
            nlinarith [abs_nonneg (pd i (cutEta S w) x)]
        _ = (d : ℝ) * (2 * M / w) ^ 2 := by simp
    calc gradSq (cutChi S w) x
        ≤ (Real.pi / 2) ^ 2 * gradSq (cutEta S w) x := gradSq_cutChi_le_gradSq_cutEta S w x
      _ ≤ (Real.pi / 2) ^ 2 * ((d : ℝ) * (2 * M / w) ^ 2) :=
          mul_le_mul_of_nonneg_left hη (sq_nonneg _)
      _ = Real.pi ^ 2 * (d : ℝ) * M ^ 2 / w ^ 2 := by ring
      _ ≤ (Real.pi ^ 2 * (d : ℝ) + 1) * M ^ 2 / w ^ 2 := by
          gcongr; linarith
  · apply le_antisymm _ (gradSq_nonneg _ _)
    calc gradSq (cutChi S w) x ≤ (Real.pi / 2) ^ 2 * gradSq (cutEta S w) x := gradSq_cutChi_le_gradSq_cutEta S w x
      _ = 0 := by rw [gradSq_cutEta_zero_of_mem hw hx, mul_zero]
  · apply le_antisymm _ (gradSq_nonneg _ _)
    calc gradSq (cutChi S w) x ≤ (Real.pi / 2) ^ 2 * gradSq (cutEta S w) x := gradSq_cutChi_le_gradSq_cutEta S w x
      _ = 0 := by rw [gradSq_cutEta_zero_of_not_mem hw hx, mul_zero]

/-! ### Its gradient: `cut_grad` -/

theorem cut_grad (d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ S w : ℝ, 0 < w → ∀ x : E d, gradSq (cut S w) x ≤ C / w ^ 2 ∧
    (x ∈ cube d (S - 2 * w) → gradSq (cut S w) x = 0) ∧ (x ∉ cube d (S - w) → gradSq (cut S w) x = 0) := by
  obtain ⟨M, hM0, hM⟩ := smoothTransition_deriv_bound
  refine ⟨(Real.pi ^ 2 * (d : ℝ) + 1) * M ^ 2, by positivity, fun S w hw x => ⟨?_, fun hx => ?_, fun hx => ?_⟩⟩
  · have hη : gradSq (cutEta S w) x ≤ (d : ℝ) * (2 * M / w) ^ 2 := by
      unfold gradSq
      calc ∑ i : Fin d, ‖pd i (cutEta S w) x‖ ^ 2
          ≤ ∑ _i : Fin d, (2 * M / w) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            have hi := pd_cutEta_bound (S := S) hM hM0 hw x i
            nlinarith [abs_nonneg (pd i (cutEta S w) x)]
        _ = (d : ℝ) * (2 * M / w) ^ 2 := by simp
    calc gradSq (cut S w) x
        ≤ (Real.pi / 2) ^ 2 * gradSq (cutEta S w) x := gradSq_cut_le_gradSq_cutEta S w x
      _ ≤ (Real.pi / 2) ^ 2 * ((d : ℝ) * (2 * M / w) ^ 2) :=
          mul_le_mul_of_nonneg_left hη (sq_nonneg _)
      _ = Real.pi ^ 2 * (d : ℝ) * M ^ 2 / w ^ 2 := by ring
      _ ≤ (Real.pi ^ 2 * (d : ℝ) + 1) * M ^ 2 / w ^ 2 := by
          gcongr; linarith
  · apply le_antisymm _ (gradSq_nonneg _ _)
    calc gradSq (cut S w) x ≤ (Real.pi / 2) ^ 2 * gradSq (cutEta S w) x := gradSq_cut_le_gradSq_cutEta S w x
      _ = 0 := by rw [gradSq_cutEta_zero_of_mem hw hx, mul_zero]
  · apply le_antisymm _ (gradSq_nonneg _ _)
    calc gradSq (cut S w) x ≤ (Real.pi / 2) ^ 2 * gradSq (cutEta S w) x := gradSq_cut_le_gradSq_cutEta S w x
      _ = 0 := by rw [gradSq_cutEta_zero_of_not_mem hw hx, mul_zero]

/-! ### Slab volume bounds and energy identity for `cube_std` -/

private lemma volume_one_slab_band_le {ν : E d} {C₁ ρ a b : ℝ} {m : ℕ}
    (hC₁ : ∀ α : ℝ, volume.real {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν - α| ≤ 1} ≤ C₁ * ρ ^ (d - 1))
    (hbm : b - a ≤ (m : ℝ)) :
    volume.real {x : E d | ‖x‖ ≤ ρ ∧ a ≤ inner ℝ x ν ∧ inner ℝ x ν ≤ b}
      ≤ ((m : ℝ) + 1) * (C₁ * ρ ^ (d - 1)) := by
  let slab : ℕ → Set (E d) := fun k =>
    {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν - (a + (k : ℝ))| ≤ 1}
  have hcov : {x : E d | ‖x‖ ≤ ρ ∧ a ≤ inner ℝ x ν ∧ inner ℝ x ν ≤ b} ⊆
      ⋃ k ∈ Finset.range (m + 1), slab k := by
    intro x ⟨hxρ, hxa, hxb⟩
    have h0 : 0 ≤ inner ℝ x ν - a := by linarith
    let k : ℕ := Nat.floor (inner ℝ x ν - a)
    have hk_le : (k : ℝ) ≤ inner ℝ x ν - a := Nat.floor_le h0
    have hk_gt : inner ℝ x ν - a < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_m : k ≤ m := by
      have : (k : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_m), hxρ, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  have hfin : ∀ k ∈ Finset.range (m + 1), volume (slab k) ≠ ⊤ := fun k _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1)
      (isCompact_closedBall (0 : E d) ρ).measure_lt_top)
  have hU_fin : volume (⋃ k ∈ Finset.range (m + 1), slab k) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le _ _)
      (lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr hfin)))
  calc volume.real {x : E d | ‖x‖ ≤ ρ ∧ a ≤ inner ℝ x ν ∧ inner ℝ x ν ≤ b}
      ≤ volume.real (⋃ k ∈ Finset.range (m + 1), slab k) :=
        ENNReal.toReal_mono hU_fin (measure_mono hcov)
    _ ≤ ∑ k ∈ Finset.range (m + 1), volume.real (slab k) :=
        measureReal_biUnion_finset_le (Finset.range (m + 1)) slab hfin
    _ ≤ ∑ _k ∈ Finset.range (m + 1), C₁ * ρ ^ (d - 1) :=
        Finset.sum_le_sum fun k _ => hC₁ (a + (k : ℝ))
    _ = ((m : ℝ) + 1) * (C₁ * ρ ^ (d - 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma volume_cube_shell_le (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ S w : ℝ, 1 ≤ w → 8 * w ≤ S →
      volume.real (cube d S \ cube d (S - 2 * w)) ≤ C * w * S ^ (d - 1) := by
  have hone : ∀ i : Fin d, ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ α : ℝ,
      volume.real {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x (EuclideanSpace.single i 1) - α| ≤ 1}
        ≤ C * ρ ^ (d - 1) :=
    fun i => one_slab hd (norm_single_one i) 1
  choose C₁ hC₁_pos hC₁ using hone
  refine ⟨8 * (∑ i : Fin d, C₁ i) * Real.sqrt d ^ (d - 1) + 1, by
    have : 0 ≤ ∑ i : Fin d, C₁ i := Finset.sum_nonneg fun i _ => le_of_lt (hC₁_pos i)
    positivity, fun S w hw1 hSw => ?_⟩
  let ρ : ℝ := Real.sqrt d * S
  have hS0 : 0 ≤ S := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hsqrt1 : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1
  have hρ1 : 1 ≤ ρ := by nlinarith
  let m : ℕ := Nat.ceil (2 * w)
  have hm_ge : 2 * w ≤ (m : ℝ) := Nat.le_ceil (2 * w)
  have hm_le : (m : ℝ) + 1 ≤ 4 * w := by
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * w)
    linarith
  let bandPos : Fin d → Set (E d) := fun i =>
    {x : E d | ‖x‖ ≤ ρ ∧ S - 2 * w ≤ inner ℝ x (EuclideanSpace.single i 1) ∧
      inner ℝ x (EuclideanSpace.single i 1) ≤ S}
  let bandNeg : Fin d → Set (E d) := fun i =>
    {x : E d | ‖x‖ ≤ ρ ∧ -S ≤ inner ℝ x (EuclideanSpace.single i 1) ∧
      inner ℝ x (EuclideanSpace.single i 1) ≤ -(S - 2 * w)}
  have hcov : cube d S \ cube d (S - 2 * w) ⊆
      (⋃ i ∈ (Finset.univ : Finset (Fin d)), bandPos i) ∪
      (⋃ i ∈ (Finset.univ : Finset (Fin d)), bandNeg i) := by
    intro x ⟨hxS, hxnot⟩
    have hxρ : ‖x‖ ≤ ρ := norm_le_of_coord_le hS0 fun j => le_of_lt (hxS j)
    have hex : ∃ i, S - 2 * w ≤ |x i| := by
      by_contra h
      apply hxnot
      intro i
      by_contra hi
      exact h ⟨i, le_of_not_gt hi⟩
    obtain ⟨i, hi⟩ := hex
    have hxi_lt := abs_lt.mp (hxS i)
    rcases le_abs.mp hi with hpos | hneg
    · left
      refine mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hxρ, ?_, ?_⟩
      · rw [inner_single_one]; exact hpos
      · rw [inner_single_one]; exact le_of_lt hxi_lt.2
    · right
      refine mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hxρ, ?_, ?_⟩
      · rw [inner_single_one]; exact le_of_lt hxi_lt.1
      · rw [inner_single_one]; linarith
  have hfinPos : ∀ i ∈ (Finset.univ : Finset (Fin d)), volume (bandPos i) ≠ ⊤ := fun i _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1) (isCompact_closedBall (0 : E d) ρ).measure_lt_top)
  have hfinNeg : ∀ i ∈ (Finset.univ : Finset (Fin d)), volume (bandNeg i) ≠ ⊤ := fun i _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1) (isCompact_closedBall (0 : E d) ρ).measure_lt_top)
  have hUpos_fin : volume (⋃ i ∈ (Finset.univ : Finset (Fin d)), bandPos i) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le _ _) (lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr hfinPos)))
  have hUneg_fin : volume (⋃ i ∈ (Finset.univ : Finset (Fin d)), bandNeg i) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le _ _) (lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr hfinNeg)))
  have hle_union : volume.real (cube d S \ cube d (S - 2 * w)) ≤
      volume.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), bandPos i) +
      volume.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), bandNeg i) := by
    change (volume _).toReal ≤ (volume _).toReal + (volume _).toReal
    rw [← ENNReal.toReal_add hUpos_fin hUneg_fin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hUpos_fin, hUneg_fin⟩)
      ((measure_mono hcov).trans (measure_union_le _ _))
  have hpos_bound : volume.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), bandPos i)
      ≤ ((m : ℝ) + 1) * (∑ i : Fin d, C₁ i) * ρ ^ (d - 1) := by
    calc volume.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), bandPos i)
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin d)), volume.real (bandPos i) :=
          measureReal_biUnion_finset_le Finset.univ bandPos hfinPos
      _ ≤ ∑ i : Fin d, ((m : ℝ) + 1) * (C₁ i * ρ ^ (d - 1)) :=
          Finset.sum_le_sum fun i _ => volume_one_slab_band_le (hC₁ i ρ hρ1) (by linarith)
      _ = ((m : ℝ) + 1) * (∑ i : Fin d, C₁ i) * ρ ^ (d - 1) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hneg_bound : volume.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), bandNeg i)
      ≤ ((m : ℝ) + 1) * (∑ i : Fin d, C₁ i) * ρ ^ (d - 1) := by
    calc volume.real (⋃ i ∈ (Finset.univ : Finset (Fin d)), bandNeg i)
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin d)), volume.real (bandNeg i) :=
          measureReal_biUnion_finset_le Finset.univ bandNeg hfinNeg
      _ ≤ ∑ i : Fin d, ((m : ℝ) + 1) * (C₁ i * ρ ^ (d - 1)) :=
          Finset.sum_le_sum fun i _ => volume_one_slab_band_le (hC₁ i ρ hρ1) (by linarith)
      _ = ((m : ℝ) + 1) * (∑ i : Fin d, C₁ i) * ρ ^ (d - 1) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, C₁ i := Finset.sum_nonneg fun i _ => le_of_lt (hC₁_pos i)
  calc volume.real (cube d S \ cube d (S - 2 * w))
      ≤ 2 * ((m : ℝ) + 1) * (∑ i : Fin d, C₁ i) * ρ ^ (d - 1) := by linarith
    _ ≤ 2 * (4 * w) * (∑ i : Fin d, C₁ i) * (Real.sqrt d * S) ^ (d - 1) := by
        change 2 * ((m : ℝ) + 1) * (∑ i : Fin d, C₁ i) * (Real.sqrt d * S) ^ (d - 1) ≤ _
        gcongr
    _ = 8 * (∑ i : Fin d, C₁ i) * Real.sqrt d ^ (d - 1) * w * S ^ (d - 1) := by
        rw [mul_pow]; ring
    _ ≤ (8 * (∑ i : Fin d, C₁ i) * Real.sqrt d ^ (d - 1) + 1) * w * S ^ (d - 1) := by
        have hwS : 0 ≤ w * S ^ (d - 1) := by positivity
        rw [add_mul, add_mul, one_mul]
        linarith

private lemma volume_two_slab_band_le {ν₀ ν : E d} {C₂ ρ a b : ℝ} {m : ℕ}
    (hC₂ : ∀ α : ℝ, volume.real {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν₀ - 0| ≤ 1 ∧ |inner ℝ x ν - α| ≤ 1}
      ≤ C₂ * ρ ^ (d - 2))
    (hbm : b - a ≤ (m : ℝ)) :
    volume.real {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν₀ - 0| ≤ 1 ∧ a ≤ inner ℝ x ν ∧ inner ℝ x ν ≤ b}
      ≤ ((m : ℝ) + 1) * (C₂ * ρ ^ (d - 2)) := by
  let slab : ℕ → Set (E d) := fun k =>
    {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν₀ - 0| ≤ 1 ∧ |inner ℝ x ν - (a + (k : ℝ))| ≤ 1}
  have hcov : {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν₀ - 0| ≤ 1 ∧ a ≤ inner ℝ x ν ∧ inner ℝ x ν ≤ b} ⊆
      ⋃ k ∈ Finset.range (m + 1), slab k := by
    intro x ⟨hxρ, hx0, hxa, hxb⟩
    have h0 : 0 ≤ inner ℝ x ν - a := by linarith
    let k : ℕ := Nat.floor (inner ℝ x ν - a)
    have hk_le : (k : ℝ) ≤ inner ℝ x ν - a := Nat.floor_le h0
    have hk_gt : inner ℝ x ν - a < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_m : k ≤ m := by
      have : (k : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_m), hxρ, hx0, ?_⟩
    rw [abs_le]
    constructor <;> linarith
  have hfin : ∀ k ∈ Finset.range (m + 1), volume (slab k) ≠ ⊤ := fun k _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1)
      (isCompact_closedBall (0 : E d) ρ).measure_lt_top)
  have hU_fin : volume (⋃ k ∈ Finset.range (m + 1), slab k) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le _ _)
      (lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr hfin)))
  calc volume.real {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x ν₀ - 0| ≤ 1 ∧ a ≤ inner ℝ x ν ∧ inner ℝ x ν ≤ b}
      ≤ volume.real (⋃ k ∈ Finset.range (m + 1), slab k) :=
        ENNReal.toReal_mono hU_fin (measure_mono hcov)
    _ ≤ ∑ k ∈ Finset.range (m + 1), volume.real (slab k) :=
        measureReal_biUnion_finset_le (Finset.range (m + 1)) slab hfin
    _ ≤ ∑ _k ∈ Finset.range (m + 1), C₂ * ρ ^ (d - 2) :=
        Finset.sum_le_sum fun k _ => hC₂ (a + (k : ℝ))
    _ = ((m : ℝ) + 1) * (C₂ * ρ ^ (d - 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma volume_wall_edge_le [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ S w : ℝ, 1 ≤ w → 8 * w ≤ S →
      volume.real (cube d S ∩ {x : E d | -1 ≤ x 0 ∧ x 0 ≤ 0} ∩
        ⋃ i ∈ (Finset.univ.erase (0 : Fin d)), {x : E d | S - 3 * w ≤ |x i|})
        ≤ C * w * S ^ (d - 2) := by
  have htwo : ∀ i : Fin d, ∃ C : ℝ, 0 < C ∧ (i ≠ 0 → ∀ ρ : ℝ, 1 ≤ ρ → ∀ α α' : ℝ,
      volume.real {x : E d | ‖x‖ ≤ ρ ∧
        |inner ℝ x (EuclideanSpace.single 0 1) - α| ≤ 1 ∧
        |inner ℝ x (EuclideanSpace.single i 1) - α'| ≤ 1} ≤ C * ρ ^ (d - 2)) := by
    intro i
    by_cases hi : i = 0
    · exact ⟨1, zero_lt_one, fun h => absurd hi h⟩
    · obtain ⟨C, hC0, hC⟩ := two_slabs hd (norm_single_one 0) (norm_single_one i)
        (single_ne_of_ne (Ne.symm hi)) (single_ne_neg_of_ne (Ne.symm hi)) 1
      exact ⟨C, hC0, fun _ => hC⟩
  choose C₂ hC₂_pos hC₂ using htwo
  refine ⟨10 * (∑ i : Fin d, C₂ i) * Real.sqrt d ^ (d - 2) + 1, by
    have : 0 ≤ ∑ i : Fin d, C₂ i := Finset.sum_nonneg fun i _ => le_of_lt (hC₂_pos i)
    positivity, fun S w hw1 hSw => ?_⟩
  let ρ : ℝ := Real.sqrt d * S
  have hS0 : 0 ≤ S := by linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hsqrt1 : 1 ≤ Real.sqrt d := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1
  have hρ1 : 1 ≤ ρ := by nlinarith
  have hρ0 : 0 ≤ ρ := by linarith
  let m : ℕ := Nat.ceil (3 * w)
  have hm_ge : 3 * w ≤ (m : ℝ) := Nat.le_ceil (3 * w)
  have hm_le : (m : ℝ) + 1 ≤ 5 * w := by
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 3 * w)
    linarith
  let bandPos : Fin d → Set (E d) := fun i =>
    {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x (EuclideanSpace.single 0 1) - 0| ≤ 1 ∧
      S - 3 * w ≤ inner ℝ x (EuclideanSpace.single i 1) ∧
      inner ℝ x (EuclideanSpace.single i 1) ≤ S}
  let bandNeg : Fin d → Set (E d) := fun i =>
    {x : E d | ‖x‖ ≤ ρ ∧ |inner ℝ x (EuclideanSpace.single 0 1) - 0| ≤ 1 ∧
      -S ≤ inner ℝ x (EuclideanSpace.single i 1) ∧
      inner ℝ x (EuclideanSpace.single i 1) ≤ -(S - 3 * w)}
  have hcov : cube d S ∩ {x : E d | -1 ≤ x 0 ∧ x 0 ≤ 0} ∩
      (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), {x : E d | S - 3 * w ≤ |x i|}) ⊆
      (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), bandPos i) ∪
      (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), bandNeg i) := by
    intro x ⟨⟨hxS, hx0⟩, hxi_mem⟩
    have hxρ : ‖x‖ ≤ ρ := norm_le_of_coord_le hS0 fun j => le_of_lt (hxS j)
    have hx0_abs : |inner ℝ x (EuclideanSpace.single 0 1) - 0| ≤ 1 := by
      rw [inner_single_one, sub_zero, abs_le]
      exact ⟨hx0.1, by linarith [hx0.2]⟩
    obtain ⟨i, hi_mem, hi⟩ := mem_iUnion₂.mp hxi_mem
    have hi' : S - 3 * w ≤ |x i| := hi
    have hxi_lt := abs_lt.mp (hxS i)
    rcases le_abs.mp hi' with hpos | hneg
    · left
      refine mem_iUnion₂.mpr ⟨i, hi_mem, hxρ, hx0_abs, ?_, ?_⟩
      · rw [inner_single_one]; exact hpos
      · rw [inner_single_one]; exact le_of_lt hxi_lt.2
    · right
      refine mem_iUnion₂.mpr ⟨i, hi_mem, hxρ, hx0_abs, ?_, ?_⟩
      · rw [inner_single_one]; exact le_of_lt hxi_lt.1
      · rw [inner_single_one]; linarith
  have hfinPos : ∀ i ∈ (Finset.univ.erase (0 : Fin d)), volume (bandPos i) ≠ ⊤ := fun i _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1) (isCompact_closedBall (0 : E d) ρ).measure_lt_top)
  have hfinNeg : ∀ i ∈ (Finset.univ.erase (0 : Fin d)), volume (bandNeg i) ≠ ⊤ := fun i _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono fun x hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.1) (isCompact_closedBall (0 : E d) ρ).measure_lt_top)
  have hUpos_fin : volume (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), bandPos i) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le _ _) (lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr hfinPos)))
  have hUneg_fin : volume (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), bandNeg i) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_biUnion_finset_le _ _) (lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr hfinNeg)))
  have hle_union : volume.real (cube d S ∩ {x : E d | -1 ≤ x 0 ∧ x 0 ≤ 0} ∩
      ⋃ i ∈ (Finset.univ.erase (0 : Fin d)), {x : E d | S - 3 * w ≤ |x i|}) ≤
      volume.real (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), bandPos i) +
      volume.real (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), bandNeg i) := by
    change (volume _).toReal ≤ (volume _).toReal + (volume _).toReal
    rw [← ENNReal.toReal_add hUpos_fin hUneg_fin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hUpos_fin, hUneg_fin⟩)
      ((measure_mono hcov).trans (measure_union_le _ _))
  have hsum_erase_le : ∑ i ∈ Finset.univ.erase (0 : Fin d), C₂ i ≤ ∑ i : Fin d, C₂ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => le_of_lt (hC₂_pos i)
  have hpos_bound : volume.real (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), bandPos i)
      ≤ ((m : ℝ) + 1) * (∑ i : Fin d, C₂ i) * ρ ^ (d - 2) := by
    calc volume.real (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), bandPos i)
        ≤ ∑ i ∈ Finset.univ.erase (0 : Fin d), volume.real (bandPos i) :=
          measureReal_biUnion_finset_le (Finset.univ.erase (0 : Fin d)) bandPos hfinPos
      _ ≤ ∑ i ∈ Finset.univ.erase (0 : Fin d), ((m : ℝ) + 1) * (C₂ i * ρ ^ (d - 2)) :=
          Finset.sum_le_sum fun i hi =>
            volume_two_slab_band_le (hC₂ i (Finset.mem_erase.mp hi).1 ρ hρ1 0) (by linarith)
      _ = ((m : ℝ) + 1) * (∑ i ∈ Finset.univ.erase (0 : Fin d), C₂ i) * ρ ^ (d - 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ ((m : ℝ) + 1) * (∑ i : Fin d, C₂ i) * ρ ^ (d - 2) := by gcongr
  have hneg_bound : volume.real (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), bandNeg i)
      ≤ ((m : ℝ) + 1) * (∑ i : Fin d, C₂ i) * ρ ^ (d - 2) := by
    calc volume.real (⋃ i ∈ (Finset.univ.erase (0 : Fin d)), bandNeg i)
        ≤ ∑ i ∈ Finset.univ.erase (0 : Fin d), volume.real (bandNeg i) :=
          measureReal_biUnion_finset_le (Finset.univ.erase (0 : Fin d)) bandNeg hfinNeg
      _ ≤ ∑ i ∈ Finset.univ.erase (0 : Fin d), ((m : ℝ) + 1) * (C₂ i * ρ ^ (d - 2)) :=
          Finset.sum_le_sum fun i hi =>
            volume_two_slab_band_le (hC₂ i (Finset.mem_erase.mp hi).1 ρ hρ1 0) (by linarith)
      _ = ((m : ℝ) + 1) * (∑ i ∈ Finset.univ.erase (0 : Fin d), C₂ i) * ρ ^ (d - 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ ((m : ℝ) + 1) * (∑ i : Fin d, C₂ i) * ρ ^ (d - 2) := by gcongr
  have hsum_nonneg : 0 ≤ ∑ i : Fin d, C₂ i := Finset.sum_nonneg fun i _ => le_of_lt (hC₂_pos i)
  calc _ ≤ 2 * ((m : ℝ) + 1) * (∑ i : Fin d, C₂ i) * ρ ^ (d - 2) := by linarith
    _ ≤ 2 * (5 * w) * (∑ i : Fin d, C₂ i) * (Real.sqrt d * S) ^ (d - 2) := by
        change 2 * ((m : ℝ) + 1) * (∑ i : Fin d, C₂ i) * (Real.sqrt d * S) ^ (d - 2) ≤ _
        gcongr
    _ = 10 * (∑ i : Fin d, C₂ i) * Real.sqrt d ^ (d - 2) * w * S ^ (d - 2) := by
        rw [mul_pow]; ring
    _ ≤ (10 * (∑ i : Fin d, C₂ i) * Real.sqrt d ^ (d - 2) + 1) * w * S ^ (d - 2) := by
        have hwS : 0 ≤ w * S ^ (d - 2) := by positivity
        rw [add_mul, add_mul, one_mul]
        linarith

private lemma integrable_seaDensity {γ : ℝ} (hγ : 1 ≤ γ) :
    Integrable (seaDensity d) (rieszMeasure γ) := by
  haveI := isFiniteMeasure_rieszMeasure hγ
  refine (integrable_const (seaDensity d 1)).mono'
    ((Monotone.measurable (fun _ _ h => seaDensity_mono h)).aestronglyMeasurable) ?_
  filter_upwards [rieszMeasure_ae γ] with θ hθ
  have hnn : 0 ≤ seaDensity d θ := measureReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact seaDensity_mono hθ.2

private lemma seaEnergy_nonneg (θ : ℝ) : 0 ≤ seaEnergy d θ :=
  integral_nonneg fun _ => le_max_right _ _

private lemma integrable_seaEnergy {γ : ℝ} (hγ : 1 ≤ γ) :
    Integrable (seaEnergy d) (rieszMeasure γ) := by
  haveI := isFiniteMeasure_rieszMeasure hγ
  refine (integrable_const (seaDensity d 1)).mono'
    continuous_seaEnergy.aestronglyMeasurable ?_
  filter_upwards [rieszMeasure_ae γ] with θ hθ
  rw [Real.norm_eq_abs, abs_of_nonneg (seaEnergy_nonneg θ), seaEnergy_eq θ hθ.1.le]
  have hkin : 0 ≤ seaKinetic d θ := integral_nonneg fun ξ => by unfold kin; positivity
  have hdens0 : 0 ≤ seaDensity d θ := measureReal_nonneg
  have hdens1 : seaDensity d θ ≤ seaDensity d 1 := seaDensity_mono hθ.2
  nlinarith [hθ.1, hθ.2]

private lemma states_eq_localEnergy {Ω : Set (E d)} (hΩ : MeasurableSet Ω) {N : ℕ} {G : Fin N → E d → ℂ}
    (hG : ∀ k, G k ∈ testFunctions Ω) {S w : ℝ} (hw : 0 < w) (θ : ℝ) :
    (∑ k, (energy (fun x => (cut S w x : ℂ) * G k x) - θ * mass (fun x => (cut S w x : ℂ) * G k x)))
      = (localEnergy θ Ω G (fun x => cut S w x ^ 2) + ∫ x, gradSq (cut S w) x * dens G x)
        - seaEnergy d θ * ∫ x in cube d S, cut S w x ^ 2 * Ω.indicator 1 x := by
  have hφ_props := cut_props (d := d) (S := S) hw
  have hφ_cd : ContDiff ℝ ∞ (cut S w : E d → ℝ) := hφ_props.1
  have hφ_diff : Differentiable ℝ (cut S w : E d → ℝ) := hφ_cd.differentiable (by simp)
  have hφ2_cd : ContDiff ℝ ∞ (fun x : E d => cut S w x ^ 2) := hφ_cd.pow 2
  have hterm : ∀ k : Fin N,
      energy (fun x => (cut S w x : ℂ) * G k x) - θ * mass (fun x => (cut S w x : ℂ) * G k x) =
        (∫ x, (cut S w x ^ 2 * (gradSq (G k) x - θ * ‖G k x‖ ^ 2)
          + 1 / 2 * ∑ i, pd i (fun y => cut S w y ^ 2) x * pd i (fun y => ‖G k y‖ ^ 2) x))
        + ∫ x, gradSq (cut S w) x * ‖G k x‖ ^ 2 := by
    intro k
    have huk := hG k
    have hu_cd : ContDiff ℝ ∞ (G k) := huk.1
    have hu_supp : HasCompactSupport (G k) := huk.2.1
    have hu_diff : Differentiable ℝ (G k) := hu_cd.differentiable (by simp)
    have hK : IsCompact (tsupport (G k)) := hu_supp.isCompact
    have hvan_u : ∀ x, x ∉ tsupport (G k) → G k x = 0 := fun x hx => by
      by_contra hne; exact hx (subset_tsupport (G k) hne)
    have hvan_pd : ∀ i x, x ∉ tsupport (G k) → pd i (G k) x = 0 :=
      fun i x hx => pd_eq_zero_of_not_mem_tsupport hx i
    have hvan_norm : ∀ x, x ∉ tsupport (G k) → ‖G k x‖ ^ 2 = 0 := fun x hx => by
      simp [hvan_u x hx]
    have hvan_grad : ∀ x, x ∉ tsupport (G k) → gradSq (G k) x = 0 := fun x hx => by
      unfold gradSq; exact Finset.sum_eq_zero fun i _ => by simp [hvan_pd i x hx]
    have hvan_pd_norm : ∀ i x, x ∉ tsupport (G k) → pd i (fun y => ‖G k y‖ ^ 2) x = 0 := fun i x hx => by
      rw [pd_norm_sq_complex (hu_diff x) i, hvan_u x hx, hvan_pd i x hx]; simp
    have hprod_cd : ContDiff ℝ ∞ (fun x => (cut S w x : ℂ) * G k x) :=
      (Complex.ofRealCLM.contDiff.comp hφ_cd).mul hu_cd
    have hint_en : Integrable (gradSq (fun x => (cut S w x : ℂ) * G k x)) :=
      (continuous_gradSq hprod_cd).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish hK fun x hx => by
          rw [gradSq_real_mul_complex (hφ_diff x) (hu_diff x), hvan_grad x hx, hvan_norm x hx]
          simp [fun i => hvan_pd_norm i x hx])
    have hint_mass : Integrable (fun x => ‖(cut S w x : ℂ) * G k x‖ ^ 2) :=
      (hprod_cd.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish hK fun x hx => by simp [hvan_u x hx])
    have hint_part1 : Integrable (fun x => cut S w x ^ 2 * (gradSq (G k) x - θ * ‖G k x‖ ^ 2)
        + 1 / 2 * ∑ i, pd i (fun y => cut S w y ^ 2) x * pd i (fun y => ‖G k y‖ ^ 2) x) := by
      have hc1 : Continuous (fun x => cut S w x ^ 2 * (gradSq (G k) x - θ * ‖G k x‖ ^ 2)
          + 1 / 2 * ∑ i, pd i (fun y => cut S w y ^ 2) x * pd i (fun y => ‖G k y‖ ^ 2) x) :=
        ((hφ2_cd.continuous.mul ((continuous_gradSq hu_cd).sub (continuous_const.mul (hu_cd.continuous.norm.pow 2))))).add
          (continuous_const.mul (continuous_finsetSum _ fun i _ =>
            (continuous_pd hφ2_cd i).mul (continuous_pd (contDiff_norm_sq_complex hu_cd) i)))
      exact hc1.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish hK fun x hx => by
        simp [hvan_grad x hx, hvan_norm x hx, fun i => hvan_pd_norm i x hx])
    have hint_part2 : Integrable (fun x => gradSq (cut S w) x * ‖G k x‖ ^ 2) :=
      ((continuous_gradSq hφ_cd).mul (hu_cd.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish hK fun x hx => by simp [hvan_norm x hx])
    unfold energy mass
    rw [← integral_const_mul, ← integral_sub hint_en (hint_mass.const_mul θ), ← integral_add hint_part1 hint_part2]
    congr 1; ext x
    rw [gradSq_real_mul_complex (hφ_diff x) (hu_diff x)]
    have hnm : ‖(cut S w x : ℂ) * G k x‖ ^ 2 = cut S w x ^ 2 * ‖G k x‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnm]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hint_p1 : ∀ k : Fin N, Integrable (fun x => cut S w x ^ 2 * (gradSq (G k) x - θ * ‖G k x‖ ^ 2)
      + 1 / 2 * ∑ i, pd i (fun y => cut S w y ^ 2) x * pd i (fun y => ‖G k y‖ ^ 2) x) := by
    intro k
    have huk := hG k
    have hu_cd : ContDiff ℝ ∞ (G k) := huk.1
    have hK : IsCompact (tsupport (G k)) := huk.2.1.isCompact
    have hu_diff : Differentiable ℝ (G k) := hu_cd.differentiable (by simp)
    have hvan_u : ∀ x, x ∉ tsupport (G k) → G k x = 0 := fun x hx => by
      by_contra hne; exact hx (subset_tsupport (G k) hne)
    have hvan_pd : ∀ i x, x ∉ tsupport (G k) → pd i (G k) x = 0 :=
      fun i x hx => pd_eq_zero_of_not_mem_tsupport hx i
    have hvan_norm : ∀ x, x ∉ tsupport (G k) → ‖G k x‖ ^ 2 = 0 := fun x hx => by simp [hvan_u x hx]
    have hvan_grad : ∀ x, x ∉ tsupport (G k) → gradSq (G k) x = 0 := fun x hx => by
      unfold gradSq; exact Finset.sum_eq_zero fun i _ => by simp [hvan_pd i x hx]
    have hvan_pd_norm : ∀ i x, x ∉ tsupport (G k) → pd i (fun y => ‖G k y‖ ^ 2) x = 0 := fun i x hx => by
      rw [pd_norm_sq_complex (hu_diff x) i, hvan_u x hx, hvan_pd i x hx]; simp
    have hc : Continuous (fun x => cut S w x ^ 2 * (gradSq (G k) x - θ * ‖G k x‖ ^ 2)
        + 1 / 2 * ∑ i, pd i (fun y => cut S w y ^ 2) x * pd i (fun y => ‖G k y‖ ^ 2) x) :=
      ((hφ2_cd.continuous.mul ((continuous_gradSq hu_cd).sub (continuous_const.mul (hu_cd.continuous.norm.pow 2))))).add
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (continuous_pd hφ2_cd i).mul (continuous_pd (contDiff_norm_sq_complex hu_cd) i)))
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_of_vanish hK fun x hx => by
      simp [hvan_grad x hx, hvan_norm x hx, fun i => hvan_pd_norm i x hx])
  have hint_p2 : ∀ k : Fin N, Integrable (fun x => gradSq (cut S w) x * ‖G k x‖ ^ 2) := by
    intro k
    have huk := hG k
    exact ((continuous_gradSq hφ_cd).mul (huk.1.continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish huk.2.1.isCompact fun x hx => by
        have h0 : G k x = 0 := by by_contra hne; exact hx (subset_tsupport (G k) hne)
        simp [h0])
  rw [← integral_finset_sum _ fun k _ => hint_p1 k, ← integral_finset_sum _ fun k _ => hint_p2 k]
  have hsum2 : (fun x => ∑ k : Fin N, gradSq (cut S w) x * ‖G k x‖ ^ 2) =
      fun x => gradSq (cut S w) x * dens G x := by
    ext x; unfold dens; rw [← Finset.mul_sum]
  have hsum1 : (fun x => ∑ k : Fin N, (cut S w x ^ 2 * (gradSq (G k) x - θ * ‖G k x‖ ^ 2)
        + 1 / 2 * ∑ i, pd i (fun y => cut S w y ^ 2) x * pd i (fun y => ‖G k y‖ ^ 2) x)) =
      fun x => cut S w x ^ 2 * (kinDens G x - θ * dens G x)
        + 1 / 2 * ∑ i, pd i (fun y => cut S w y ^ 2) x * pd i (dens G) x := by
    ext x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold kinDens dens
    congr 1
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact (pd_finset_sum Finset.univ (fun k _ =>
      ((contDiff_norm_sq_complex (hG k).1).differentiable (by simp)).differentiableAt) i).symm
  rw [hsum1, hsum2]
  have hint_sum1 : Integrable (fun x => cut S w x ^ 2 * (kinDens G x - θ * dens G x)
      + 1 / 2 * ∑ i, pd i (fun y => cut S w y ^ 2) x * pd i (dens G) x) := by
    rw [← hsum1]
    exact integrable_finset_sum _ fun k _ => hint_p1 k
  have hvan_ind : ∀ x, x ∉ cube d S → cut S w x ^ 2 * (seaEnergy d θ * Ω.indicator 1 x) = 0 := by
    intro x hx
    have hx' : x ∉ cube d (S - w) := fun h => hx fun i => lt_trans (h i) (by linarith)
    rw [hφ_props.2.2.2.1 x hx']; simp
  have hint_sea : Integrable (fun x => cut S w x ^ 2 * (seaEnergy d θ * Ω.indicator 1 x)) := by
    have heq : (fun x => cut S w x ^ 2 * (seaEnergy d θ * Ω.indicator 1 x)) =
        (cube d S).indicator (fun x => cut S w x ^ 2 * (seaEnergy d θ * Ω.indicator 1 x)) := by
      ext x
      by_cases hx : x ∈ cube d S
      · simp [hx]
      · simp [hx, hvan_ind x hx]
    rw [heq]
    refine IntegrableOn.integrable_indicator ?_ (isOpen_cube S).measurableSet
    haveI : IsFiniteMeasure (volume.restrict (cube d S)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact volume_cube_lt_top S⟩
    have hm : AEStronglyMeasurable (fun x => cut S w x ^ 2 * (seaEnergy d θ * Ω.indicator 1 x))
        (volume.restrict (cube d S)) :=
      (hφ2_cd.continuous.aestronglyMeasurable).mul
        (aestronglyMeasurable_const.mul ((aestronglyMeasurable_const).indicator hΩ))
    refine (integrable_const |seaEnergy d θ|).mono' hm (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : cut S w x ^ 2 ≤ 1 := by
      have h0 := hφ_props.2.1 x
      have h1' := hφ_props.2.2.1 x
      nlinarith
    have h2 : |Ω.indicator (1 : E d → ℝ) x| ≤ 1 := by
      by_cases hx : x ∈ Ω <;> simp [hx]
    calc cut S w x ^ 2 * (|seaEnergy d θ| * |Ω.indicator (1 : E d → ℝ) x|)
        ≤ 1 * (|seaEnergy d θ| * 1) := by gcongr
      _ = |seaEnergy d θ| := by ring
  have hsea_eq : ∫ x, cut S w x ^ 2 * (seaEnergy d θ * Ω.indicator 1 x) =
      seaEnergy d θ * ∫ x in cube d S, cut S w x ^ 2 * Ω.indicator 1 x := by
    have heq : (fun x => cut S w x ^ 2 * (seaEnergy d θ * Ω.indicator 1 x)) =
        (cube d S).indicator (fun x => seaEnergy d θ * (cut S w x ^ 2 * Ω.indicator 1 x)) := by
      ext x
      by_cases hx : x ∈ cube d S
      · simp [hx]; ring
      · simp [hx, hvan_ind x hx]
    rw [heq, integral_indicator (isOpen_cube S).measurableSet, integral_const_mul]
  have hloc : localEnergy θ Ω G (fun x => cut S w x ^ 2) =
      (∫ x, (cut S w x ^ 2 * (kinDens G x - θ * dens G x)
        + 1 / 2 * ∑ i, pd i (fun y => cut S w y ^ 2) x * pd i (dens G) x))
      + ∫ x, cut S w x ^ 2 * (seaEnergy d θ * Ω.indicator 1 x) := by
    unfold localEnergy
    rw [← integral_add hint_sum1 hint_sea]
    congr 1; ext x; ring
  rw [hloc, hsea_eq]
  ring

private lemma pd_wall_zero [NeZero d] (x : E d) (i : Fin d) :
    pd i (fun y : E d => wall (y 0)) x = if i = 0 then deriv wall (x 0) else 0 := by
  have hcd : ContDiff ℝ ∞ (fun y : E d => wall (y 0)) := contDiff_wall.comp (contDiff_coord 0)
  rw [pd_eq_deriv ((hcd.differentiable (by simp)).differentiableAt) i]
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    have heq : (fun t : ℝ => wall ((x + t • EuclideanSpace.single (0 : Fin d) (1 : ℝ) : E d) 0)) =
        fun t : ℝ => wall (x 0 + t) := by
      ext t; simp
    rw [heq]
    have hw_diff : Differentiable ℝ wall := contDiff_wall.differentiable (by simp)
    have h0 : x 0 + (0 : ℝ) = x 0 := add_zero (x 0)
    have h1 := (hw_diff (x 0)).hasDerivAt
    rw [← h0] at h1
    have hc := h1.comp (0 : ℝ) (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0))
    rw [h0, mul_one] at hc
    exact hc.deriv
  · simp only [hi, ↓reduceIte]
    have heq : (fun t : ℝ => wall ((x + t • EuclideanSpace.single i (1 : ℝ) : E d) 0)) =
        fun _ : ℝ => wall (x 0) := by
      ext t; simp [Ne.symm hi]
    rw [heq]
    simp

private lemma gradSq_psi_le [NeZero d] (S w : ℝ) (x : E d) :
    gradSq (fun y : E d => cutChi S w y * wall (y 0)) x
      ≤ 2 * gradSq (cutChi S w) x + 2 * cutChi S w x ^ 2 * deriv wall (x 0) ^ 2 := by
  have hχ_diff : DifferentiableAt ℝ (cutChi S w) x :=
    ((contDiff_cutChi S w).differentiable (by simp)).differentiableAt
  have hw_diff : DifferentiableAt ℝ (fun y : E d => wall (y 0)) x :=
    ((contDiff_wall.comp (contDiff_coord 0)).differentiable (by simp)).differentiableAt
  have hwall_sq : wall (x 0) ^ 2 ≤ 1 := by
    have h0 := wall_nonneg (x 0)
    have h1 := wall_le_one (x 0)
    nlinarith
  have hsum_wall : ∑ i : Fin d, (if i = 0 then deriv wall (x 0) else 0) ^ 2 = deriv wall (x 0) ^ 2 := by
    rw [Finset.sum_eq_single (0 : Fin d)]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  unfold gradSq
  calc ∑ i : Fin d, ‖pd i (fun y => cutChi S w y * wall (y 0)) x‖ ^ 2
      ≤ ∑ i : Fin d, (2 * ‖pd i (cutChi S w) x‖ ^ 2
          + 2 * cutChi S w x ^ 2 * (if i = 0 then deriv wall (x 0) else 0) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [pd_mul_real hχ_diff hw_diff i, pd_wall_zero x i]
        simp only [Real.norm_eq_abs, sq_abs]
        have hsq : (pd i (cutChi S w) x * wall (x 0)
              + cutChi S w x * (if i = 0 then deriv wall (x 0) else 0)) ^ 2
            ≤ 2 * (pd i (cutChi S w) x * wall (x 0)) ^ 2
              + 2 * (cutChi S w x * (if i = 0 then deriv wall (x 0) else 0)) ^ 2 := by
          nlinarith [sq_nonneg (pd i (cutChi S w) x * wall (x 0)
            - cutChi S w x * (if i = 0 then deriv wall (x 0) else 0))]
        have h1 : (pd i (cutChi S w) x * wall (x 0)) ^ 2 ≤ pd i (cutChi S w) x ^ 2 := by
          calc (pd i (cutChi S w) x * wall (x 0)) ^ 2
              = pd i (cutChi S w) x ^ 2 * wall (x 0) ^ 2 := by ring
            _ ≤ pd i (cutChi S w) x ^ 2 * 1 := mul_le_mul_of_nonneg_left hwall_sq (sq_nonneg _)
            _ = pd i (cutChi S w) x ^ 2 := mul_one _
        nlinarith [mul_pow (cutChi S w x) (if i = 0 then deriv wall (x 0) else 0) 2]
    _ = 2 * (∑ i : Fin d, ‖pd i (cutChi S w) x‖ ^ 2)
        + 2 * cutChi S w x ^ 2 * (∑ i : Fin d, (if i = 0 then deriv wall (x 0) else 0) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * (∑ i : Fin d, ‖pd i (cutChi S w) x‖ ^ 2) + 2 * cutChi S w x ^ 2 * deriv wall (x 0) ^ 2 := by
        rw [hsum_wall]

/-! ### The cube at the origin: `cube_std` -/

theorem cube_std [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E d), IsOpen Ω →
    volume Ω ≠ ⊤ → ∀ (N : ℕ) (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ), IsBessel Ω v →
    (∀ k, MeasurableSet (occ k)) → ∀ S w : ℝ, 1 ≤ w → 8 * w ≤ S →
    Integrable (fun θ => localEnergy θ Ω (occFam v occ θ) (fun x => cut S w x ^ 2)
      + ∫ x, gradSq (cut S w) x * dens (occFam v occ θ) x) (rieszMeasure γ) ∧
    surfaceConst γ d * (2 * S) ^ (d - 1) ≤
      (∫ θ, (localEnergy θ Ω (occFam v occ θ) (fun x => cut S w x ^ 2)
        + ∫ x, gradSq (cut S w) x * dens (occFam v occ θ) x) ∂(rieszMeasure γ))
      + C * (S ^ (d - 1) / w + volume.real ((cube d S \ cube d (S - 3 * w)) ∩ symmDiff Ω (halfSpace d))
        + w * S ^ (d - 2)) := by
  obtain ⟨C_grad, hC_grad_pos, hC_grad⟩ := cutChi_grad d
  obtain ⟨C_w, hC_w_pos, hC_w⟩ := deriv_wall_bound
  obtain ⟨C_s1, hC_s1_pos, hC_s1⟩ := volume_cube_shell_le (d := d) hd
  obtain ⟨C_s2, hC_s2_pos, hC_s2⟩ := volume_wall_edge_le (d := d) hd
  let I_dens : ℝ := ∫ θ, seaDensity d θ ∂(rieszMeasure γ)
  let I_en : ℝ := ∫ θ, seaEnergy d θ ∂(rieszMeasure γ)
  have hI_dens_nn : 0 ≤ I_dens := integral_nonneg fun _ => measureReal_nonneg
  have hI_en_nn : 0 ≤ I_en := integral_nonneg fun _ => seaEnergy_nonneg _
  let C : ℝ := max (I_dens * (2 * C_grad * C_s1))
    (max I_en (I_dens * (2 * C_w ^ 2 * C_s2) + I_en * C_s2)) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max (I_dens * (2 * C_grad * C_s1))
        (max I_en (I_dens * (2 * C_w ^ 2 * C_s2) + I_en * C_s2)) := by
      exact le_trans hI_en_nn (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith
  refine ⟨C, hC_pos, fun Ω hΩ _hvol N v occ hv hocc S w hw1 hSw => ?_⟩
  have hw0 : 0 < w := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hφ_props := cut_props (d := d) (S := S) hw0
  have hO_open : IsOpen ((Ω ∩ cube d (S - w / 2)) ∪
      (halfSpace d ∩ ⋃ i : Fin d, {x : E d | S - 3 * w < |x i|})) :=
    (hΩ.inter (isOpen_cube _)).union (isOpen_halfSpace.inter
      (isOpen_iUnion fun i => isOpen_lt continuous_const (continuous_abs.comp (continuous_coord i))))
  let c : Cell d :=
    { S := S
      one_le := hS1
      O := (Ω ∩ cube d (S - w / 2)) ∪ (halfSpace d ∩ ⋃ i : Fin d, {x : E d | S - 3 * w < |x i|})
      isOpen_O := hO_open
      K := closedCube d (S - w / 2)
      isCompact_K := isCompact_closedCube (S - w / 2)
      K_subset := fun x hx i => lt_of_le_of_lt (hx i) (by linarith)
      ψ := fun x => cutChi S w x * wall (x 0)
      smooth_ψ := (contDiff_cutChi S w).mul (contDiff_wall.comp (contDiff_coord 0))
      nonneg_ψ := fun x => mul_nonneg (cutChi_nonneg S w x) (wall_nonneg (x 0))
      le_one_ψ := fun x => mul_le_one₀ (cutChi_le_one S w x) (wall_nonneg (x 0)) (wall_le_one (x 0))
      tsupport_ψ := by
        let F : Set (E d) := {x : E d | x 0 ≤ -(1 / 2)} ∩ ⋃ i : Fin d, {x : E d | S - 2 * w ≤ |x i|}
        have hF_closed : IsClosed F :=
          (isClosed_le (continuous_coord 0) continuous_const).inter
            (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const
              (continuous_abs.comp (continuous_coord i)))
        have hsupp_sub : Function.support (fun x => cutChi S w x * wall (x 0)) ⊆ F := by
          intro x hx
          have hne : cutChi S w x * wall (x 0) ≠ 0 := hx
          have hχ_ne : cutChi S w x ≠ 0 := left_ne_zero_of_mul hne
          have hw_ne : wall (x 0) ≠ 0 := right_ne_zero_of_mul hne
          refine ⟨?_, ?_⟩
          · by_contra hgt
            exact hw_ne (wall_eq_zero (le_of_not_ge hgt))
          · have hnot : x ∉ cube d (S - 2 * w) := fun h => hχ_ne (cutChi_eq_zero hw0 h)
            have hex : ∃ i, S - 2 * w ≤ |x i| := by
              by_contra h
              apply hnot
              intro i
              by_contra hi
              exact h ⟨i, le_of_not_gt hi⟩
            obtain ⟨i, hi⟩ := hex
            exact mem_iUnion.mpr ⟨i, hi⟩
        have hF_sub : F ⊆ (Ω ∩ cube d (S - w / 2)) ∪
            (halfSpace d ∩ ⋃ i : Fin d, {x : E d | S - 3 * w < |x i|}) := by
          intro x ⟨hx0, hxi⟩
          right
          obtain ⟨i, hi⟩ := mem_iUnion.mp hxi
          have hx0' : x 0 ≤ -(1 / 2) := hx0
          have hi' : S - 2 * w ≤ |x i| := hi
          exact ⟨by show x 0 < 0; linarith, mem_iUnion.mpr ⟨i, by show S - 3 * w < |x i|; linarith⟩⟩
        exact (closure_minimal hsupp_sub hF_closed).trans hF_sub
      O_eq := fun x hx => by
        have hex : ∃ i, S - w / 2 < |x i| := by
          by_contra h
          apply hx
          intro i
          by_contra hi
          exact h ⟨i, lt_of_not_ge hi⟩
        obtain ⟨i, hi⟩ := hex
        constructor
        · rintro (⟨_, hcube⟩ | ⟨hhs, _⟩)
          · exact absurd (hcube i) (not_lt.mpr (le_of_lt hi))
          · exact hhs
        · intro hhs
          right
          exact ⟨hhs, mem_iUnion.mpr ⟨i, by show S - 3 * w < |x i|; linarith⟩⟩
      ψ_eq := fun x hx => by
        have hnot : x ∉ cube d (S - w) := fun h => hx fun i => le_trans (le_of_lt (h i)) (by linarith)
        rw [cutChi_eq_one hw0 hnot, one_mul]
      n := N
      G := fun k x => (cut S w x : ℂ) * v k x
      smooth_G := fun l => (Complex.ofRealCLM.contDiff.comp hφ_props.1).mul (hv.mem l).1
      tsupport_G := fun l => by
        let F : Set (E d) := tsupport (v l) ∩ closedCube d (S - w)
        have hF_closed : IsClosed F :=
          (isClosed_tsupport (v l)).inter (isCompact_closedCube (S - w)).isClosed
        have hsupp : Function.support (fun x => (cut S w x : ℂ) * v l x) ⊆ F := by
          intro x hx
          have hne : (cut S w x : ℂ) * v l x ≠ 0 := hx
          have hφ_ne : cut S w x ≠ 0 := fun h => left_ne_zero_of_mul hne (by simp [h])
          have hv_ne : v l x ≠ 0 := right_ne_zero_of_mul hne
          refine ⟨subset_tsupport (v l) hv_ne, ?_⟩
          have hcube : x ∈ cube d (S - w) := by
            by_contra hnot
            exact hφ_ne (hφ_props.2.2.2.1 x hnot)
          exact cube_subset_closedCube (S - w) hcube
        refine (closure_minimal hsupp hF_closed).trans fun x ⟨hx_ts, hx_cl⟩ => ⟨?_, ?_⟩
        · left
          exact ⟨(hv.mem l).2.2 hx_ts, fun i => lt_of_le_of_lt (hx_cl i) (by linarith)⟩
        · intro i; exact le_trans (hx_cl i) (by linarith)
      occ := occ
      measurable_occ := hocc
      dom := fun θ _ h hh => by
        have hle_sum : ∑ l, (occ l).indicator (fun _ => ‖ip (fun x => (cut S w x : ℂ) * v l x) h‖ ^ 2) θ
            ≤ ∑ l, ‖ip (v l) (fun x => (cut S w x : ℂ) * h x)‖ ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hip : ip (fun x => (cut S w x : ℂ) * v l x) h =
              ip (v l) (fun x => (cut S w x : ℂ) * h x) := by
            unfold ip
            congr 1; ext x
            simp only [map_mul, Complex.conj_ofReal]
            ring
          rw [hip]
          by_cases hl : θ ∈ occ l
          · simp [hl]
          · simp only [Set.indicator, hl, ↓reduceIte]
            exact sq_nonneg _
        have hφh_lp : MemLp (fun x => (cut S w x : ℂ) * h x) 2 := by
          refine hh.mono
            ((Complex.ofRealCLM.continuous.comp hφ_props.1.continuous).aestronglyMeasurable.mul hh.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun x => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_props.2.1 x)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hφ_props.2.2.1 x)
        have hbess := hv.bessel (fun x => (cut S w x : ℂ) * h x) hφh_lp
        have hint_h2 : Integrable (fun x => ‖h x‖ ^ 2) := by
          have h1 := hh.integrable_norm_rpow (by simp) (by simp)
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h1
        have hint1 : Integrable (fun x => ‖(cut S w x : ℂ) * h x‖ ^ 2) := by
          refine hint_h2.mono' ((hφh_lp.aestronglyMeasurable.norm).pow 2) (Filter.Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have hsq1 : cut S w x ^ 2 ≤ 1 := by nlinarith [hφ_props.2.1 x, hφ_props.2.2.1 x]
          nlinarith [sq_nonneg ‖h x‖]
        have hint2 : Integrable (fun x => (1 - (cutChi S w x * wall (x 0)) ^ 2) * ‖h x‖ ^ 2) := by
          have hψ_cont : Continuous (fun x : E d => cutChi S w x * wall (x 0)) :=
            (contDiff_cutChi S w).continuous.mul (contDiff_wall.continuous.comp (continuous_coord 0))
          refine hint_h2.mono'
            (((continuous_const.sub (hψ_cont.pow 2)).aestronglyMeasurable).mul
              ((hh.aestronglyMeasurable.norm).pow 2))
            (Filter.Eventually.of_forall fun x => ?_)
          have hψ0 : 0 ≤ cutChi S w x * wall (x 0) := mul_nonneg (cutChi_nonneg S w x) (wall_nonneg (x 0))
          have hψ1 : cutChi S w x * wall (x 0) ≤ 1 :=
            mul_le_one₀ (cutChi_le_one S w x) (wall_nonneg (x 0)) (wall_le_one (x 0))
          have h1 : 0 ≤ 1 - (cutChi S w x * wall (x 0)) ^ 2 := by nlinarith
          have h2 : 1 - (cutChi S w x * wall (x 0)) ^ 2 ≤ 1 := by nlinarith
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (sq_nonneg _))]
          nlinarith [sq_nonneg ‖h x‖]
        refine (hle_sum.trans hbess).trans (integral_mono hint1 hint2 fun x => ?_)
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hsq := cut_sq_add_cutChi_sq S w x
        have hwsq : wall (x 0) ^ 2 ≤ 1 := by nlinarith [wall_nonneg (x 0), wall_le_one (x 0)]
        have hle_coef : cut S w x ^ 2 ≤ 1 - (cutChi S w x * wall (x 0)) ^ 2 := by
          have : (cutChi S w x * wall (x 0)) ^ 2 ≤ cutChi S w x ^ 2 := by
            rw [mul_pow]
            exact mul_le_of_le_one_right (sq_nonneg _) hwsq
          linarith
        exact mul_le_mul_of_nonneg_right hle_coef (sq_nonneg _) }
  -- Step 2: Exact decomposition of `c.sea θ + c.states θ`
  haveI : IsFiniteMeasure (volume.restrict (cube d S)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_cube_lt_top S⟩
  have hint_gpsi : IntegrableOn (gradSq c.ψ) (cube d S) :=
    ((continuous_gradSq c.smooth_ψ).continuousOn.integrableOn_compact (isCompact_closedCube S)).mono_set
      (cube_subset_closedCube S)
  have hint_O : IntegrableOn (c.O.indicator (1 : E d → ℝ)) (cube d S) :=
    (integrable_const (1 : ℝ)).indicator c.isOpen_O.measurableSet
  have hint_psi2 : IntegrableOn (fun x => c.ψ x ^ 2) (cube d S) :=
    ((c.smooth_ψ.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedCube S)).mono_set
      (cube_subset_closedCube S)
  have hint_O_sub : IntegrableOn (fun x => c.O.indicator (1 : E d → ℝ) x - c.ψ x ^ 2) (cube d S) :=
    hint_O.sub hint_psi2
  have hint_phi2O : IntegrableOn (fun x => cut S w x ^ 2 * Ω.indicator 1 x) (cube d S) := by
    have hm : AEStronglyMeasurable (fun x => cut S w x ^ 2 * Ω.indicator 1 x) (volume.restrict (cube d S)) :=
      ((hφ_props.1.continuous.pow 2).aestronglyMeasurable).mul
        ((aestronglyMeasurable_const).indicator hΩ.measurableSet)
    refine (integrable_const (1 : ℝ)).mono' hm (Filter.Eventually.of_forall fun x => ?_)
    have h1 : cut S w x ^ 2 ≤ 1 := by nlinarith [hφ_props.2.1 x, hφ_props.2.2.1 x]
    have h2 : 0 ≤ Ω.indicator (1 : E d → ℝ) x ∧ Ω.indicator (1 : E d → ℝ) x ≤ 1 := by
      by_cases hx : x ∈ Ω <;> simp [hx]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) h2.1)]
    nlinarith
  let A : ℝ := ∫ x in cube d S, gradSq c.ψ x
  let B : ℝ := ∫ x in cube d S, (c.O.indicator 1 x - c.ψ x ^ 2 - cut S w x ^ 2 * Ω.indicator 1 x)
  let bracket : ℝ → ℝ := fun θ =>
    localEnergy θ Ω (occFam v occ θ) (fun x => cut S w x ^ 2)
      + ∫ x, gradSq (cut S w) x * dens (occFam v occ θ) x
  have hdecomp : ∀ θ : ℝ, c.sea θ + c.states θ = bracket θ + seaDensity d θ * A + seaEnergy d θ * B := by
    intro θ
    have hsea : c.sea θ = seaDensity d θ * A +
        seaEnergy d θ * ∫ x in cube d S, (c.O.indicator 1 x - c.ψ x ^ 2) := by
      unfold Cell.sea
      change ∫ x in cube d S, (seaDensity d θ * gradSq c.ψ x +
          seaEnergy d θ * (c.O.indicator 1 x - c.ψ x ^ 2)) = _
      rw [integral_add (hint_gpsi.const_mul _) (hint_O_sub.const_mul _),
        integral_const_mul, integral_const_mul]
    have hstates_eq : c.states θ = ∑ k, (energy (fun x => (cut S w x : ℂ) * occFam v occ θ k x)
        - θ * mass (fun x => (cut S w x : ℂ) * occFam v occ θ k x)) := by
      unfold Cell.states
      refine Finset.sum_congr rfl fun k _ => ?_
      change (occ k).indicator (fun θ => energy (fun x => (cut S w x : ℂ) * v k x) -
          θ * mass (fun x => (cut S w x : ℂ) * v k x)) θ = _
      by_cases hk : θ ∈ occ k
      · rw [indicator_of_mem hk]
        have h1 : (fun x : E d => (cut S w x : ℂ) * occFam v occ θ k x) =
            fun x => (cut S w x : ℂ) * v k x := by
          ext x; simp [occFam, hk]
        rw [h1]
      · have h0 : (fun x : E d => (cut S w x : ℂ) * occFam v occ θ k x) = 0 := by
          ext x; simp [occFam, hk]
        have hen0 : energy (0 : E d → ℂ) = 0 := by unfold energy gradSq pd; simp
        have hma0 : mass (0 : E d → ℂ) = 0 := by unfold mass; simp
        simp [hk, h0, hen0, hma0]
    have hst := states_eq_localEnergy (S := S) hΩ.measurableSet (isBessel_occFam hv occ θ).mem hw0 θ
    have hB : B = (∫ x in cube d S, (c.O.indicator 1 x - c.ψ x ^ 2))
        - ∫ x in cube d S, cut S w x ^ 2 * Ω.indicator 1 x :=
      integral_sub hint_O_sub hint_phi2O
    rw [hsea, hstates_eq, hst, hB]
    dsimp only [bracket]
    ring
  -- Step 3: Integrability of `bracket`
  have hint_dens : Integrable (seaDensity d) (rieszMeasure γ) := integrable_seaDensity hγ
  have hint_en : Integrable (seaEnergy d) (rieszMeasure γ) := integrable_seaEnergy hγ
  have hint_bracket : Integrable bracket (rieszMeasure γ) := by
    have heq : bracket = fun θ => (c.sea θ + c.states θ) - seaDensity d θ * A - seaEnergy d θ * B := by
      ext θ; linarith [hdecomp θ]
    rw [heq]
    exact ((c.integrable hγ).sub (hint_dens.mul_const A)).sub (hint_en.mul_const B)
  -- Step 4: Bound `A`
  let E_wall : Set (E d) := cube d S ∩ {x : E d | -1 ≤ x 0 ∧ x 0 ≤ 0} ∩
    ⋃ i ∈ (Finset.univ.erase (0 : Fin d)), {x : E d | S - 3 * w ≤ |x i|}
  have hE_wall_meas : MeasurableSet E_wall :=
    ((isOpen_cube S).measurableSet.inter
      ((isClosed_le continuous_const (continuous_coord 0)).measurableSet.inter
        (isClosed_le (continuous_coord 0) continuous_const).measurableSet)).inter
      (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
        (isClosed_le continuous_const (continuous_abs.comp (continuous_coord i))).measurableSet)
  have hA_bound : A ≤ 2 * C_grad * C_s1 * (S ^ (d - 1) / w) + 2 * C_w ^ 2 * C_s2 * (w * S ^ (d - 2)) := by
    have hshell_meas : MeasurableSet (cube d S \ cube d (S - 2 * w)) :=
      (isOpen_cube S).measurableSet.diff (isOpen_cube (S - 2 * w)).measurableSet
    have hpt : ∀ x ∈ cube d S, gradSq c.ψ x ≤
        (cube d S \ cube d (S - 2 * w)).indicator (fun _ => 2 * (C_grad / w ^ 2)) x
          + E_wall.indicator (fun _ => 2 * C_w ^ 2) x := by
      intro x hxS
      have h1 : gradSq (cutChi S w) x ≤ (cube d S \ cube d (S - 2 * w)).indicator (fun _ => C_grad / w ^ 2) x := by
        by_cases hmem : x ∈ cube d (S - 2 * w)
        · rw [(hC_grad S w hw0 x).2.1 hmem]
          exact indicator_nonneg (fun _ _ => by positivity) x
        · have hdiff : x ∈ cube d S \ cube d (S - 2 * w) := ⟨hxS, hmem⟩
          rw [indicator_of_mem hdiff]
          exact (hC_grad S w hw0 x).1
      have h2 : cutChi S w x ^ 2 * deriv wall (x 0) ^ 2 ≤ E_wall.indicator (fun _ => C_w ^ 2) x := by
        by_cases hzero : cutChi S w x = 0 ∨ deriv wall (x 0) = 0
        · rcases hzero with h | h <;>
            simp [h, indicator_nonneg (fun _ _ => sq_nonneg C_w) x]
        · push Not at hzero
          have hx0_icc := (hC_w (x 0)).2 hzero.2
          have hnot2w : x ∉ cube d (S - 2 * w) := fun h => hzero.1 (cutChi_eq_zero hw0 h)
          have hex : ∃ i, S - 2 * w ≤ |x i| := by
            by_contra h
            apply hnot2w
            intro i
            by_contra hi
            exact h ⟨i, le_of_not_gt hi⟩
          obtain ⟨i, hi⟩ := hex
          have hi0 : i ≠ 0 := by
            intro heq
            subst heq
            have habs : |x 0| ≤ 1 := abs_le.mpr ⟨hx0_icc.1, by linarith [hx0_icc.2]⟩
            linarith
          have hxE : x ∈ E_wall := ⟨⟨hxS, hx0_icc.1, by linarith [hx0_icc.2]⟩,
            mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩,
              by show S - 3 * w ≤ |x i|; linarith⟩⟩
          rw [indicator_of_mem hxE]
          have hχ2 : cutChi S w x ^ 2 ≤ 1 := by nlinarith [cutChi_nonneg S w x, cutChi_le_one S w x]
          have hdw2 : deriv wall (x 0) ^ 2 ≤ C_w ^ 2 := by
            have := (hC_w (x 0)).1
            rw [← sq_abs (deriv wall (x 0))]
            nlinarith [abs_nonneg (deriv wall (x 0))]
          calc cutChi S w x ^ 2 * deriv wall (x 0) ^ 2 ≤ 1 * C_w ^ 2 :=
                mul_le_mul hχ2 hdw2 (sq_nonneg _) zero_le_one
            _ = C_w ^ 2 := one_mul _
      have hpsi_le : gradSq c.ψ x ≤ 2 * gradSq (cutChi S w) x + 2 * cutChi S w x ^ 2 * deriv wall (x 0) ^ 2 :=
        gradSq_psi_le S w x
      have h1' : 2 * gradSq (cutChi S w) x ≤
          (cube d S \ cube d (S - 2 * w)).indicator (fun _ => 2 * (C_grad / w ^ 2)) x := by
        by_cases hm : x ∈ cube d S \ cube d (S - 2 * w) <;> simp [hm] at h1 ⊢ <;> linarith
      have h2' : 2 * cutChi S w x ^ 2 * deriv wall (x 0) ^ 2 ≤ E_wall.indicator (fun _ => 2 * C_w ^ 2) x := by
        by_cases hm : x ∈ E_wall <;> simp [hm] at h2 ⊢ <;> linarith
      linarith
    have hint_r1 : IntegrableOn ((cube d S \ cube d (S - 2 * w)).indicator (fun _ => 2 * (C_grad / w ^ 2))) (cube d S) :=
      (integrable_const _).indicator hshell_meas
    have hint_r2 : IntegrableOn (E_wall.indicator (fun _ => 2 * C_w ^ 2)) (cube d S) :=
      (integrable_const _).indicator hE_wall_meas
    have hint_r : IntegrableOn (fun x =>
        (cube d S \ cube d (S - 2 * w)).indicator (fun _ => 2 * (C_grad / w ^ 2)) x +
        E_wall.indicator (fun _ => 2 * C_w ^ 2) x) (cube d S) :=
      hint_r1.add hint_r2
    have hint_le := setIntegral_mono_on hint_gpsi hint_r (isOpen_cube S).measurableSet hpt
    rw [integral_add hint_r1 hint_r2, setIntegral_indicator hshell_meas, setIntegral_indicator hE_wall_meas,
      inter_eq_right.mpr diff_subset, inter_eq_right.mpr (fun x hx => hx.1.1),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hint_le
    have hs1 := hC_s1 S w hw1 hSw
    have hs2 := hC_s2 S w hw1 hSw
    have hterm1 : volume.real (cube d S \ cube d (S - 2 * w)) * (2 * (C_grad / w ^ 2))
        ≤ 2 * C_grad * C_s1 * (S ^ (d - 1) / w) := by
      calc volume.real (cube d S \ cube d (S - 2 * w)) * (2 * (C_grad / w ^ 2))
          ≤ (C_s1 * w * S ^ (d - 1)) * (2 * (C_grad / w ^ 2)) :=
            mul_le_mul_of_nonneg_right hs1 (by positivity)
        _ = 2 * C_grad * C_s1 * (S ^ (d - 1) / w) := by field_simp <;> ring
    have hterm2 : volume.real E_wall * (2 * C_w ^ 2) ≤ 2 * C_w ^ 2 * C_s2 * (w * S ^ (d - 2)) := by
      calc volume.real E_wall * (2 * C_w ^ 2)
          ≤ (C_s2 * w * S ^ (d - 2)) * (2 * C_w ^ 2) :=
            mul_le_mul_of_nonneg_right hs2 (by positivity)
        _ = 2 * C_w ^ 2 * C_s2 * (w * S ^ (d - 2)) := by ring
    linarith
  -- Step 5: Bound `B`
  let E_sym : Set (E d) := (cube d S \ cube d (S - 3 * w)) ∩ symmDiff Ω (halfSpace d)
  have hE_sym_meas : MeasurableSet E_sym :=
    ((isOpen_cube S).measurableSet.diff (isOpen_cube (S - 3 * w)).measurableSet).inter
      (hΩ.measurableSet.symmDiff isOpen_halfSpace.measurableSet)
  have hB_bound : B ≤ volume.real E_sym + C_s2 * (w * S ^ (d - 2)) := by
    have hpt : ∀ x ∈ cube d S,
        c.O.indicator 1 x - c.ψ x ^ 2 - cut S w x ^ 2 * Ω.indicator 1 x ≤
          E_sym.indicator (fun _ => (1 : ℝ)) x + E_wall.indicator (fun _ => (1 : ℝ)) x := by
      intro x hxS
      have hnn : 0 ≤ E_sym.indicator (fun _ => (1 : ℝ)) x + E_wall.indicator (fun _ => (1 : ℝ)) x :=
        add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x) (indicator_nonneg (fun _ _ => zero_le_one) x)
      by_cases h3w : x ∈ cube d (S - 3 * w)
      · have h2w : x ∈ cube d (S - 2 * w) := fun i => lt_trans (h3w i) (by linarith)
        have hφ1 : cut S w x = 1 := hφ_props.2.2.2.2 x h2w
        have hχ0 : cutChi S w x = 0 := cutChi_eq_zero hw0 h2w
        have hO_iff : x ∈ c.O ↔ x ∈ Ω := by
          constructor
          · rintro (⟨hxΩ, _⟩ | ⟨_, hxi⟩)
            · exact hxΩ
            · obtain ⟨i, hi⟩ := mem_iUnion.mp hxi
              have hi' : S - 3 * w < |x i| := hi
              exact absurd (h3w i) (not_lt.mpr (le_of_lt hi'))
          · intro hxΩ
            left
            exact ⟨hxΩ, fun i => lt_trans (h3w i) (by linarith)⟩
        have hind : c.O.indicator (1 : E d → ℝ) x = Ω.indicator (1 : E d → ℝ) x := by
          by_cases hxΩ : x ∈ Ω
          · simp [hxΩ, hO_iff.mpr hxΩ]
          · simp [hxΩ, mt hO_iff.mp hxΩ]
        have hpsi0 : c.ψ x = 0 := by show cutChi S w x * wall (x 0) = 0; rw [hχ0, zero_mul]
        have hval : c.O.indicator (1 : E d → ℝ) x - c.ψ x ^ 2 - cut S w x ^ 2 * Ω.indicator (1 : E d → ℝ) x = 0 := by
          rw [hpsi0, hφ1, hind]; ring
        linarith
      · have hf_le_one : c.O.indicator (1 : E d → ℝ) x - c.ψ x ^ 2 - cut S w x ^ 2 * Ω.indicator (1 : E d → ℝ) x ≤ 1 := by
          have h1 : c.O.indicator (1 : E d → ℝ) x ≤ 1 := by by_cases hxO : x ∈ c.O <;> simp [hxO]
          have h2 : 0 ≤ cut S w x ^ 2 * Ω.indicator (1 : E d → ℝ) x :=
            mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) x)
          nlinarith [sq_nonneg (c.ψ x)]
        by_cases hsym : x ∈ symmDiff Ω (halfSpace d)
        · have hxEs : x ∈ E_sym := ⟨⟨hxS, h3w⟩, hsym⟩
          have h1 : E_sym.indicator (fun _ => (1 : ℝ)) x = 1 := indicator_of_mem hxEs _
          have h2 : 0 ≤ E_wall.indicator (fun _ => (1 : ℝ)) x := indicator_nonneg (fun _ _ => zero_le_one) x
          linarith
        · by_cases hxΩ : x ∈ Ω
          · have hxhs : x ∈ halfSpace d := by
              by_contra hnot
              exact hsym (Or.inl ⟨hxΩ, hnot⟩)
            by_cases hx1 : x 0 ≤ -1
            · have hw1' : wall (x 0) = 1 := wall_eq_one hx1
              have hO1 : c.O.indicator (1 : E d → ℝ) x ≤ 1 := by by_cases hxO : x ∈ c.O <;> simp [hxO]
              have hΩ1 : Ω.indicator (1 : E d → ℝ) x = 1 := indicator_of_mem hxΩ _
              have hsq := cut_sq_add_cutChi_sq S w x
              have hpsi_eq : c.ψ x = cutChi S w x := by
                show cutChi S w x * wall (x 0) = cutChi S w x
                rw [hw1', mul_one]
              rw [hpsi_eq, hΩ1, mul_one]
              linarith
            · have hx0_gt : -1 < x 0 := lt_of_not_ge hx1
              have hx0_lt : x 0 < 0 := hxhs
              have hex : ∃ i, S - 3 * w ≤ |x i| := by
                by_contra h
                apply h3w
                intro i
                by_contra hi
                exact h ⟨i, le_of_not_gt hi⟩
              obtain ⟨i, hi⟩ := hex
              have hi0 : i ≠ 0 := by
                intro heq
                subst heq
                have habs : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
                linarith
              have hxEw : x ∈ E_wall := ⟨⟨hxS, le_of_lt hx0_gt, le_of_lt hx0_lt⟩,
                mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩, hi⟩⟩
              have h1 : E_wall.indicator (fun _ => (1 : ℝ)) x = 1 := indicator_of_mem hxEw _
              have h2 : 0 ≤ E_sym.indicator (fun _ => (1 : ℝ)) x := indicator_nonneg (fun _ _ => zero_le_one) x
              linarith
          · have hxnhs : x ∉ halfSpace d := fun hhs => hsym (Or.inr ⟨hhs, hxΩ⟩)
            have hxnO : x ∉ c.O := by
              rintro (⟨h1, _⟩ | ⟨h2, _⟩)
              · exact hxΩ h1
              · exact hxnhs h2
            have hO0 : c.O.indicator (1 : E d → ℝ) x = 0 := by simp [hxnO]
            have hΩ0 : Ω.indicator (1 : E d → ℝ) x = 0 := by simp [hxΩ]
            rw [hO0, hΩ0, mul_zero]
            nlinarith [sq_nonneg (c.ψ x)]
    have hint_B : IntegrableOn (fun x => c.O.indicator 1 x - c.ψ x ^ 2 - cut S w x ^ 2 * Ω.indicator 1 x) (cube d S) :=
      hint_O_sub.sub hint_phi2O
    have hint_Es : IntegrableOn (E_sym.indicator (fun _ => (1 : ℝ))) (cube d S) :=
      (integrable_const (1 : ℝ)).indicator hE_sym_meas
    have hint_Ew : IntegrableOn (E_wall.indicator (fun _ => (1 : ℝ))) (cube d S) :=
      (integrable_const (1 : ℝ)).indicator hE_wall_meas
    have hint_E : IntegrableOn (fun x => E_sym.indicator (fun _ => (1 : ℝ)) x +
        E_wall.indicator (fun _ => (1 : ℝ)) x) (cube d S) :=
      hint_Es.add hint_Ew
    have hint_le := setIntegral_mono_on hint_B hint_E (isOpen_cube S).measurableSet hpt
    rw [integral_add hint_Es hint_Ew, setIntegral_indicator hE_sym_meas, setIntegral_indicator hE_wall_meas,
      inter_eq_right.mpr (fun x hx => hx.1.1), inter_eq_right.mpr (fun x hx => hx.1.1),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hint_le
    have hs2' : volume.real E_wall ≤ C_s2 * (w * S ^ (d - 2)) :=
      (hC_s2 S w hw1 hSw).trans_eq (by ring)
    linarith
  -- Step 6: Integrate over `rieszMeasure γ` and apply `surfaceConst_le`
  refine ⟨hint_bracket, ?_⟩
  have hcell_eq : c.cellEnergy γ = (∫ θ, bracket θ ∂(rieszMeasure γ)) + I_dens * A + I_en * B := by
    unfold Cell.cellEnergy
    have hfun : (fun θ => c.sea θ + c.states θ) = fun θ => bracket θ + seaDensity d θ * A + seaEnergy d θ * B :=
      funext hdecomp
    have hint_bd : Integrable (fun θ => bracket θ + seaDensity d θ * A) (rieszMeasure γ) :=
      hint_bracket.add (hint_dens.mul_const A)
    rw [hfun, integral_add hint_bd (hint_en.mul_const B),
      integral_add hint_bracket (hint_dens.mul_const A), integral_mul_const, integral_mul_const]
  have hsurf : surfaceConst γ d * (2 * S) ^ (d - 1) ≤ c.cellEnergy γ := surfaceConst_le hd hγ c
  have htermA : I_dens * A ≤ I_dens * (2 * C_grad * C_s1) * (S ^ (d - 1) / w)
      + I_dens * (2 * C_w ^ 2 * C_s2) * (w * S ^ (d - 2)) :=
    (mul_le_mul_of_nonneg_left hA_bound hI_dens_nn).trans_eq (by ring)
  have htermB : I_en * B ≤ I_en * volume.real E_sym + I_en * C_s2 * (w * S ^ (d - 2)) :=
    (mul_le_mul_of_nonneg_left hB_bound hI_en_nn).trans_eq (by ring)
  have hc1 : I_dens * (2 * C_grad * C_s1) ≤ C := by
    dsimp only [C]; linarith [le_max_left (I_dens * (2 * C_grad * C_s1))
      (max I_en (I_dens * (2 * C_w ^ 2 * C_s2) + I_en * C_s2))]
  have hc2 : I_en ≤ C := by
    dsimp only [C]
    have := le_trans (le_max_left I_en (I_dens * (2 * C_w ^ 2 * C_s2) + I_en * C_s2))
      (le_max_right (I_dens * (2 * C_grad * C_s1)) _)
    linarith
  have hc3 : I_dens * (2 * C_w ^ 2 * C_s2) + I_en * C_s2 ≤ C := by
    dsimp only [C]
    have := le_trans (le_max_right I_en (I_dens * (2 * C_w ^ 2 * C_s2) + I_en * C_s2))
      (le_max_right (I_dens * (2 * C_grad * C_s1)) _)
    linarith
  have hnn1 : 0 ≤ S ^ (d - 1) / w := by positivity
  have hnn2 : 0 ≤ volume.real E_sym := measureReal_nonneg
  have hnn3 : 0 ≤ w * S ^ (d - 2) := by positivity
  have herr : I_dens * A + I_en * B ≤ C * (S ^ (d - 1) / w + volume.real E_sym + w * S ^ (d - 2)) := by
    calc I_dens * A + I_en * B
        ≤ (I_dens * (2 * C_grad * C_s1) * (S ^ (d - 1) / w)
            + I_dens * (2 * C_w ^ 2 * C_s2) * (w * S ^ (d - 2)))
          + (I_en * volume.real E_sym + I_en * C_s2 * (w * S ^ (d - 2))) := add_le_add htermA htermB
      _ = I_dens * (2 * C_grad * C_s1) * (S ^ (d - 1) / w) + I_en * volume.real E_sym
          + (I_dens * (2 * C_w ^ 2 * C_s2) + I_en * C_s2) * (w * S ^ (d - 2)) := by ring
      _ ≤ C * (S ^ (d - 1) / w) + C * volume.real E_sym + C * (w * S ^ (d - 2)) := by gcongr
      _ = C * (S ^ (d - 1) / w + volume.real E_sym + w * S ^ (d - 2)) := by ring
  linarith

/-! ### Invariance under rigid motions for `cube_general` -/

private lemma vec_eq_sum_single (x : E d) : x = ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  change coordCLM k x = coordCLM k (∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ))
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul, coordCLM_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro h; exact absurd (Finset.mem_univ k) h

private lemma rigid_orthog (U : E d ≃ₗᵢ[ℝ] E d) (j k : Fin d) :
    ∑ i : Fin d, U (EuclideanSpace.single i 1) j * U (EuclideanSpace.single i 1) k =
      if j = k then 1 else 0 := by
  have hcoord : ∀ i m : Fin d, U (EuclideanSpace.single i 1) m = U.symm (EuclideanSpace.single m 1) i := by
    intro i m
    calc U (EuclideanSpace.single i 1) m
        = inner ℝ (U (EuclideanSpace.single i 1)) (EuclideanSpace.single m 1) := (inner_single_one _ _).symm
      _ = inner ℝ (U (EuclideanSpace.single i 1)) (U (U.symm (EuclideanSpace.single m 1))) := by
            rw [U.apply_symm_apply]
      _ = inner ℝ (EuclideanSpace.single i 1) (U.symm (EuclideanSpace.single m 1)) := U.inner_map_map _ _
      _ = inner ℝ (U.symm (EuclideanSpace.single m 1)) (EuclideanSpace.single i 1) := real_inner_comm _ _
      _ = U.symm (EuclideanSpace.single m 1) i := inner_single_one _ _
  simp_rw [hcoord]
  rw [← inner_eq_sum, U.symm.inner_map_map, inner_single_one]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

private lemma pd_comp_rigid {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) {f : E d → F} {z : E d}
    (hf : DifferentiableAt ℝ f (U z + p)) (i : Fin d) :
    pd i (fun w => f (U w + p)) z =
      ∑ j : Fin d, U (EuclideanSpace.single i 1) j • pd j f (U z + p) := by
  have hT : HasFDerivAt (fun w : E d => U w + p) U.toContinuousLinearEquiv.toContinuousLinearMap z :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const p
  have hcomp := hf.hasFDerivAt.comp z hT
  unfold pd
  change fderiv ℝ (f ∘ fun w : E d => U w + p) z (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]
  change fderiv ℝ f (U z + p) (U (EuclideanSpace.single i 1)) = _
  conv_lhs => rw [vec_eq_sum_single (U (EuclideanSpace.single i 1))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]

private lemma sum_pd_mul_comp_rigid (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) {f g : E d → ℝ} {z : E d}
    (hf : DifferentiableAt ℝ f (U z + p)) (hg : DifferentiableAt ℝ g (U z + p)) :
    ∑ i : Fin d, pd i (fun w => f (U w + p)) z * pd i (fun w => g (U w + p)) z =
      ∑ j : Fin d, pd j f (U z + p) * pd j g (U z + p) := by
  simp_rw [pd_comp_rigid p U hf, pd_comp_rigid p U hg, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∑ k : Fin d, ∑ i : Fin d,
      U (EuclideanSpace.single i 1) j * pd j f (U z + p) *
        (U (EuclideanSpace.single i 1) k * pd k g (U z + p)) =
      ∑ k : Fin d, (∑ i : Fin d, U (EuclideanSpace.single i 1) j * U (EuclideanSpace.single i 1) k) *
        (pd j f (U z + p) * pd k g (U z + p)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hinner]
  simp_rw [rigid_orthog U j]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma gradSq_comp_rigid_real (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) {f : E d → ℝ} {z : E d}
    (hf : DifferentiableAt ℝ f (U z + p)) :
    gradSq (fun w => f (U w + p)) z = gradSq f (U z + p) := by
  unfold gradSq
  have heq : ∀ (h : E d → ℝ) (x : E d), ∑ i : Fin d, ‖pd i h x‖ ^ 2 = ∑ i : Fin d, pd i h x * pd i h x := by
    intro h x; refine Finset.sum_congr rfl fun i _ => ?_; rw [Real.norm_eq_abs, sq_abs, sq]
  rw [heq, heq]
  exact sum_pd_mul_comp_rigid p U hf hf

private lemma gradSq_comp_rigid_complex (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) {f : E d → ℂ} {z : E d}
    (hf : DifferentiableAt ℝ f (U z + p)) :
    gradSq (fun w => f (U w + p)) z = gradSq f (U z + p) := by
  have hre : DifferentiableAt ℝ (fun y => (f y).re) (U z + p) :=
    Complex.reCLM.differentiableAt.comp (U z + p) hf
  have him : DifferentiableAt ℝ (fun y => (f y).im) (U z + p) :=
    Complex.imCLM.differentiableAt.comp (U z + p) hf
  have hT_diff : DifferentiableAt ℝ (fun w : E d => U w + p) z :=
    U.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.add (differentiableAt_const p)
  have hcomp_diff : DifferentiableAt ℝ (fun w => f (U w + p)) z := hf.comp z hT_diff
  have hsplit : ∀ (g : E d → ℂ) (x : E d), DifferentiableAt ℝ g x →
      gradSq g x = gradSq (fun y => (g y).re) x + gradSq (fun y => (g y).im) x := by
    intro g x hg
    unfold gradSq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [complex_norm_sq_eq, ← pd_re hg i, ← pd_im hg i]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hsplit (fun w => f (U w + p)) z hcomp_diff, hsplit f (U z + p) hf,
    gradSq_comp_rigid_real p U hre, gradSq_comp_rigid_real p U him]

private lemma linearIsometryEquiv_measurePreserving (U : E d ≃ₗᵢ[ℝ] E d) :
    MeasurePreserving U volume volume := by
  have hmeas : Measurable U := U.continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  let f : E d →ₗ[ℝ] E d := U.symm.toLinearEquiv.toLinearMap
  have hpre : U ⁻¹' s = f '' s := by
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · intro hx
      exact ⟨U x, hx, U.symm_apply_apply x⟩
    · rintro ⟨y, hy, h⟩
      have h' : U.symm y = x := h
      rw [← h', U.apply_symm_apply]
      exact hy
  have hball_eq : f '' Metric.ball (0 : E d) 1 = Metric.ball (0 : E d) 1 := by
    ext x
    simp only [mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ‖U.symm y‖ < 1
      rwa [U.symm.norm_map]
    · intro hx
      refine ⟨U x, ?_, U.symm_apply_apply x⟩
      rwa [U.norm_map]
  have hball_vol := Measure.addHaar_image_linearMap volume f (Metric.ball (0 : E d) 1)
  rw [hball_eq] at hball_vol
  have hb0 : volume (Metric.ball (0 : E d) 1) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hbtop : volume (Metric.ball (0 : E d) 1) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E d) 1).measure_lt_top)
  have hdet : ENNReal.ofReal |LinearMap.det f| = 1 := by
    have h1 : volume (Metric.ball (0 : E d) 1) * ENNReal.ofReal |LinearMap.det f| =
        volume (Metric.ball (0 : E d) 1) * 1 := by
      rw [mul_one, mul_comm, ← hball_vol]
    exact (ENNReal.mul_right_inj hb0 hbtop).mp h1
  rw [hpre, Measure.addHaar_image_linearMap volume f s, hdet, one_mul]

/-! ### A cube in general position: `cube_general` -/

/-- The same in a cube with arbitrary center `p` and axes `U e_i`. -/
theorem cube_general [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E d), IsOpen Ω →
    volume Ω ≠ ⊤ → ∀ (N : ℕ) (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ), IsBessel Ω v →
    (∀ k, MeasurableSet (occ k)) → ∀ (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (S w : ℝ), 1 ≤ w → 8 * w ≤ S →
    Integrable (fun θ => localEnergy θ Ω (occFam v occ θ) (fun x => cutAt p U S w x ^ 2)
      + ∫ x, gradSq (cutAt p U S w) x * dens (occFam v occ θ) x) (rieszMeasure γ) ∧
    surfaceConst γ d * (2 * S) ^ (d - 1) ≤
      (∫ θ, (localEnergy θ Ω (occFam v occ θ) (fun x => cutAt p U S w x ^ 2)
        + ∫ x, gradSq (cutAt p U S w) x * dens (occFam v occ θ) x) ∂(rieszMeasure γ))
      + C * (S ^ (d - 1) / w
        + volume.real ((cubeAt p U S \ cubeAt p U (S - 3 * w)) ∩ symmDiff Ω (halfAt p U)) + w * S ^ (d - 2)) := by
  obtain ⟨C, hC_pos, hstd⟩ := cube_std (d := d) hd hγ
  refine ⟨C, hC_pos, fun Ω hΩ hvol N v occ hv hocc p U S w hw1 hSw => ?_⟩
  have hw0 : 0 < w := by linarith
  let hT : E d ≃ₜ E d := U.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight p)
  let eT : E d ≃ᵐ E d := hT.toMeasurableEquiv
  have heT_apply : ∀ z : E d, eT z = U z + p := fun _ => rfl
  have heT_symm_apply : ∀ y : E d, eT.symm y = U.symm (y - p) := fun y => by
    change U.toContinuousLinearEquiv.symm (y + (-p)) = U.symm (y - p)
    rw [← sub_eq_add_neg]; rfl
  have hmp : MeasurePreserving eT volume volume :=
    (measurePreserving_add_right volume p).comp (linearIsometryEquiv_measurePreserving U)
  have hmp_symm : MeasurePreserving eT.symm volume volume := by
    have h1 : (eT.symm : E d → E d) = (U.symm : E d → E d) ∘ (· + (-p)) := by
      ext y; rw [heT_symm_apply]; simp [sub_eq_add_neg]
    have h2 : MeasurePreserving ((U.symm : E d → E d) ∘ (· + (-p))) volume volume :=
      (linearIsometryEquiv_measurePreserving U.symm).comp (measurePreserving_add_right volume (-p))
    rwa [← h1] at h2
  let Ω' : Set (E d) := eT ⁻¹' Ω
  let v' : Fin N → E d → ℂ := fun k z => v k (U z + p)
  have hΩ'_open : IsOpen Ω' := hΩ.preimage hT.continuous
  have hΩ'_vol : volume Ω' ≠ ⊤ := by
    change volume (eT ⁻¹' Ω) ≠ ⊤
    rwa [hmp.measure_preimage_emb eT.measurableEmbedding]
  have hv' : IsBessel Ω' v' := by
    refine ⟨fun l => ?_, fun h hh => ?_⟩
    · have hl := hv.mem l
      have hcd : ContDiff ℝ ∞ (v' l) :=
        hl.1.comp (U.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const)
      have hts_sub : tsupport (v' l) ⊆ hT ⁻¹' (tsupport (v l)) := by
        refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport (v l)).preimage hT.continuous)
        exact subset_tsupport (v l) hz
      have hcomp_pre : IsCompact (hT ⁻¹' (tsupport (v l))) := by
        have heq : hT ⁻¹' (tsupport (v l)) = hT.symm '' (tsupport (v l)) := by
          ext z
          simp only [mem_preimage, mem_image]
          constructor
          · intro hz; exact ⟨hT z, hz, hT.symm_apply_apply z⟩
          · rintro ⟨y, hy, rfl⟩; simpa using hy
        rw [heq]
        exact hl.2.1.isCompact.image hT.symm.continuous
      have hsupp : HasCompactSupport (v' l) :=
        hcomp_pre.of_isClosed_subset (isClosed_tsupport (v' l)) hts_sub
      exact ⟨hcd, hsupp, hts_sub.trans (preimage_mono hl.2.2)⟩
    · have hh' : MemLp (h ∘ eT.symm) 2 := hh.comp_measurePreserving hmp_symm
      have hip_eq : ∀ l : Fin N, ip (v' l) h = ip (v l) (h ∘ eT.symm) := fun l => by
        unfold ip
        dsimp only [Function.comp_apply]
        have := hmp.integral_comp' (g := fun y => (starRingEnd ℂ) (v l y) * h (eT.symm y))
        rw [← this]
        congr 1; ext z
        dsimp only [v']
        rw [eT.symm_apply_apply, heT_apply]
      have hnorm_eq : ∫ y, ‖h (eT.symm y)‖ ^ 2 = ∫ z, ‖h z‖ ^ 2 := by
        have := hmp.integral_comp' (g := fun y => ‖h (eT.symm y)‖ ^ 2)
        rw [← this]
        congr 1; ext z
        rw [eT.symm_apply_apply]
      have hb := hv.bessel (h ∘ eT.symm) hh'
      dsimp only [Function.comp_apply] at hb
      rw [hnorm_eq] at hb
      simp_rw [hip_eq]
      exact hb
  have hres := hstd Ω' hΩ'_open hΩ'_vol N v' occ hv' hocc S w hw1 hSw
  -- Identify the integrands via rigid motion invariance
  have hcutAt_comp : ∀ z : E d, cutAt p U S w (U z + p) = cut S w z := fun z => by
    simp [cutAt]
  have hcutAt_cd : ContDiff ℝ ∞ (cutAt p U S w) :=
    (cut_props (d := d) (S := S) hw0).1.comp
      (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))
  have hcutAt_diff : Differentiable ℝ (cutAt p U S w) := hcutAt_cd.differentiable (by simp)
  have hocc_eq : ∀ θ k z, occFam v' occ θ k z = occFam v occ θ k (U z + p) := fun θ k z => by
    by_cases hk : θ ∈ occ k <;> simp [occFam, hk, v']
  have hdens_eq : ∀ θ z, dens (occFam v' occ θ) z = dens (occFam v occ θ) (U z + p) := fun θ z => by
    unfold dens; exact Finset.sum_congr rfl fun k _ => by rw [hocc_eq]
  have hkin_eq : ∀ θ z, kinDens (occFam v' occ θ) z = kinDens (occFam v occ θ) (U z + p) := fun θ z => by
    unfold kinDens
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfun : occFam v' occ θ k = fun w => occFam v occ θ k (U w + p) := funext fun w => hocc_eq θ k w
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (occFam v occ θ k) (U z + p) :=
      (((isBessel_occFam hv occ θ).mem k).1.differentiable (by simp)).differentiableAt
    exact gradSq_comp_rigid_complex p U hdiff
  have hlocal_eq : ∀ θ : ℝ,
      localEnergy θ Ω' (occFam v' occ θ) (fun z => cut S w z ^ 2) =
        localEnergy θ Ω (occFam v occ θ) (fun y => cutAt p U S w y ^ 2) := by
    intro θ
    unfold localEnergy
    have hcomp := hmp.integral_comp' (g := fun y =>
      (cutAt p U S w y ^ 2 * (kinDens (occFam v occ θ) y - θ * dens (occFam v occ θ) y
        + seaEnergy d θ * Ω.indicator 1 y)
      + 1 / 2 * ∑ i, pd i (fun y' => cutAt p U S w y' ^ 2) y * pd i (dens (occFam v occ θ)) y))
    rw [← hcomp]
    congr 1; ext z
    rw [heT_apply, hcutAt_comp z, hkin_eq θ z, hdens_eq θ z]
    have hind : Ω'.indicator (1 : E d → ℝ) z = Ω.indicator (1 : E d → ℝ) (U z + p) := by
      by_cases hz : U z + p ∈ Ω
      · have hz' : z ∈ Ω' := hz
        simp [hz, hz']
      · have hz' : z ∉ Ω' := hz
        simp [hz, hz']
    rw [hind]
    congr 1
    congr 1
    have hf1 : (fun z' => cut S w z' ^ 2) = fun z' => cutAt p U S w (U z' + p) ^ 2 :=
      funext fun z' => by rw [hcutAt_comp]
    have hf2 : dens (occFam v' occ θ) = fun z' => dens (occFam v occ θ) (U z' + p) :=
      funext fun z' => hdens_eq θ z'
    have hdiff1 : DifferentiableAt ℝ (fun y => cutAt p U S w y ^ 2) (U z + p) :=
      (hcutAt_diff (U z + p)).pow 2
    have hdiff2 : DifferentiableAt ℝ (dens (occFam v occ θ)) (U z + p) := by
      have hcd : ContDiff ℝ ∞ (dens (occFam v occ θ)) :=
        contDiff_finset_sum fun k _ => contDiff_norm_sq_complex ((isBessel_occFam hv occ θ).mem k).1
      exact (hcd.differentiable (by simp)).differentiableAt
    rw [hf1, hf2]
    exact sum_pd_mul_comp_rigid p U hdiff1 hdiff2
  have hgrad_int_eq : ∀ θ : ℝ,
      ∫ z, gradSq (cut S w) z * dens (occFam v' occ θ) z =
        ∫ y, gradSq (cutAt p U S w) y * dens (occFam v occ θ) y := by
    intro θ
    have hcomp := hmp.integral_comp' (g := fun y => gradSq (cutAt p U S w) y * dens (occFam v occ θ) y)
    rw [← hcomp]
    congr 1; ext z
    rw [heT_apply, hdens_eq θ z]
    have hf : cut S w = fun z' => cutAt p U S w (U z' + p) := funext fun z' => (hcutAt_comp z').symm
    rw [hf, gradSq_comp_rigid_real p U (hcutAt_diff (U z + p))]
  have hvol_eq : volume.real ((cube d S \ cube d (S - 3 * w)) ∩ symmDiff Ω' (halfSpace d)) =
      volume.real ((cubeAt p U S \ cubeAt p U (S - 3 * w)) ∩ symmDiff Ω (halfAt p U)) := by
    have hpre : eT ⁻¹' ((cubeAt p U S \ cubeAt p U (S - 3 * w)) ∩ symmDiff Ω (halfAt p U)) =
        (cube d S \ cube d (S - 3 * w)) ∩ symmDiff Ω' (halfSpace d) := by
      ext z
      simp [cubeAt, halfAt, Ω', heT_apply, symmDiff_def]
    change (volume _).toReal = (volume _).toReal
    rw [← hpre, hmp.measure_preimage_emb eT.measurableEmbedding]
  have hfun_eq : (fun θ => localEnergy θ Ω' (occFam v' occ θ) (fun z => cut S w z ^ 2)
        + ∫ z, gradSq (cut S w) z * dens (occFam v' occ θ) z) =
      fun θ => localEnergy θ Ω (occFam v occ θ) (fun y => cutAt p U S w y ^ 2)
        + ∫ y, gradSq (cutAt p U S w) y * dens (occFam v occ θ) y := by
    ext θ
    rw [hlocal_eq θ, hgrad_int_eq θ]
  rw [hfun_eq, hvol_eq] at hres
  exact hres

end OptimalBalls

end
