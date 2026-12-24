-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Defs

/-! # Plancherel's theorem for functions, and the energy of a test function in momentum space -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- A smooth function with compact support is a Schwartz function. -/
private lemma exists_schwartz {u : E d → ℂ} (hs : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    ∃ U : SchwartzMap (E d) ℂ, (U : E d → ℂ) = u :=
  ⟨hc.toSchwartzMap hs, rfl⟩

private lemma continuous_fourier_aux {f : E d → ℂ} (h1 : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ (E d)) Real.continuous_fourierChar
    continuous_inner h1

/-- The Fourier transform is self-adjoint, for a Schwartz function and an integrable function. -/
private lemma fourier_flip_aux (G : SchwartzMap (E d) ℂ) {f : E d → ℂ} (h1 : Integrable f) :
    ∫ ξ, 𝓕 (G : E d → ℂ) ξ • f ξ = ∫ x, G x • 𝓕 f x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (E d))
    (μ := (volume : Measure (E d))) (ν := (volume : Measure (E d)))
    Real.continuous_fourierChar continuous_inner G.integrable h1
  rw [flip_innerₗ] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The `L²` Fourier transform of `f ∈ L¹ ∩ L²` is the Fourier integral, almost everywhere. -/
private lemma toLp_fourier_ae {f : E d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (E d))) : E d → ℂ) =ᵐ[volume] 𝓕 f := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable one_le_two) (continuous_fourier_aux h1).locallyIntegrable ?_
  intro g hg hgs
  have hG1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgs.comp_left (by simp)
  have hG2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  obtain ⟨G, hG0⟩ := exists_schwartz hG2 hG1
  have hG : ∀ x, G x = ((g x : ℝ) : ℂ) := by
    intro x
    rw [hG0]
    simp
  have k := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq (h2.toLp f)) G
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at k
  have e1 : ∫ x, g x • (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (E d))) x
      = ∫ x, G x • (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (E d))) x := by
    simp only [hG, Complex.real_smul, smul_eq_mul]
  have e2 : ∫ x, (𝓕 G : SchwartzMap (E d) ℂ) x • (h2.toLp f : Lp ℂ 2 (volume : Measure (E d))) x
      = ∫ x, 𝓕 (G : E d → ℂ) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have e3 : ∫ x, G x • 𝓕 f x = ∫ x, g x • 𝓕 f x := by
    simp only [hG, Complex.real_smul, smul_eq_mul]
  exact e1.trans (k.symm.trans (e2.trans ((fourier_flip_aux G h1).trans e3)))

/-- The inner product of `L²` in terms of representatives. -/
private lemma inner_ip_aux {f g : E d → ℂ} (F G : Lp ℂ 2 (volume : Measure (E d)))
    (hF : (F : E d → ℂ) =ᵐ[volume] f) (hG : (G : E d → ℂ) =ᵐ[volume] g) :
    inner ℂ F G = ip f g := by
  refine (L2.inner_def (𝕜 := ℂ) F G).trans ?_
  unfold ip
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with x h3 h4
  rw [h3, h4]
  exact RCLike.inner_apply' _ _

set_option maxHeartbeats 1000000 in
private lemma inner_fourier_aux (F G : Lp ℂ 2 (volume : Measure (E d))) :
    inner ℂ (𝓕 F : Lp ℂ 2 (volume : Measure (E d))) (𝓕 G : Lp ℂ 2 (volume : Measure (E d)))
      = inner ℂ F G :=
  Lp.inner_fourier_eq F G

set_option maxHeartbeats 1000000 in
private lemma parseval_aux {f g : E d → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg1 : Integrable g) (hg2 : MemLp g 2) : ip (𝓕 f) (𝓕 g) = ip f g := by
  have a := inner_ip_aux _ _ (toLp_fourier_ae hf1 hf2) (toLp_fourier_ae hg1 hg2)
  have b := inner_ip_aux _ _ hf2.coeFn_toLp hg2.coeFn_toLp
  exact a.symm.trans ((inner_fourier_aux _ _).trans b)

private lemma ip_self_aux (f : E d → ℂ) : ip f f = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  unfold ip
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Complex.conj_mul', Complex.ofReal_pow]

theorem plancherel {f : E d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  refine ⟨MemLp.ae_eq (toLp_fourier_ae h1 h2) (Lp.memLp _), ?_⟩
  have h := (ip_self_aux (𝓕 f)).symm.trans ((parseval_aux h1 h2 h1 h2).trans (ip_self_aux f))
  exact Complex.ofReal_injective h

private lemma memLp_neg_aux {f : E d → ℂ} (h2 : MemLp f 2) : MemLp (fun x => f (-x)) 2 :=
  h2.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure (E d)))

theorem plancherel_inv {f : E d → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕⁻ f) 2 ∧ ∫ ξ, ‖𝓕⁻ f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Real.fourierInv_eq_fourier_comp_neg f]
  have h := plancherel h1.comp_neg (memLp_neg_aux h2)
  exact ⟨h.1, h.2.trans (integral_neg_eq_self (fun x => ‖f x‖ ^ 2) (volume : Measure (E d)))⟩

theorem parseval {f g : E d → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ip (𝓕 f) (𝓕 g) = ip f g :=
  parseval_aux hf1 hf2 hg1 hg2

theorem parseval_inv {f g : E d → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) (hg1 : Integrable g)
    (hg2 : MemLp g 2) : ip (𝓕⁻ f) (𝓕⁻ g) = ip f g := by
  have hf := Real.fourierInv_eq_fourier_comp_neg f
  have hg := Real.fourierInv_eq_fourier_comp_neg g
  rw [hf, hg]
  have h := parseval_aux hf1.comp_neg (memLp_neg_aux hf2) hg1.comp_neg (memLp_neg_aux hg2)
  exact h.trans (integral_neg_eq_self (fun x => (starRingEnd ℂ) (f x) * g x)
    (volume : Measure (E d)))

/-- The Fourier transform of a test function decays faster than every power. -/
theorem fourier_decay {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) (n : ℕ) :
    ∃ C : ℝ, ∀ ξ, ‖𝓕 u ξ‖ ≤ C * (1 + ‖ξ‖) ^ (-(n : ℝ)) := by
  obtain ⟨hs, hc, -⟩ := hu
  obtain ⟨U, hU⟩ := exists_schwartz hs hc
  have key := fun ξ : E d => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := ((n, 0) : ℕ × ℕ)) (k := n) (n := 0) le_rfl le_rfl (𝓕 U : SchwartzMap (E d) ℂ) ξ
  simp only [norm_iteratedFDeriv_zero, SchwartzMap.fourier_coe, hU] at key
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ ξ : E d, (1 + ‖ξ‖) ^ n * ‖𝓕 u ξ‖ ≤ C := ⟨_, key⟩
  refine ⟨C, fun ξ => ?_⟩
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos n),
    mul_comm]
  exact hC ξ

theorem fourier_pd {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) (i : Fin d) (ξ : E d) :
    𝓕 (pd i u) ξ = (2 * Real.pi * ξ i * Complex.I) * 𝓕 u ξ := by
  obtain ⟨hs, hc, -⟩ := hu
  have hi : Integrable u := hs.continuous.integrable_of_hasCompactSupport hc
  have hd : Differentiable ℝ u := hs.differentiable (by simp)
  have hf' : Integrable (fderiv ℝ u) :=
    (hs.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  have e : 𝓕 (pd i u) ξ = 𝓕 (fderiv ℝ u) ξ (EuclideanSpace.single i (1 : ℝ)) :=
    (Real.fourier_continuousLinearMap_apply (f := fderiv ℝ u)
      (a := EuclideanSpace.single i (1 : ℝ)) (v := ξ) hf').symm
  have hin : innerSL ℝ ξ (EuclideanSpace.single i (1 : ℝ)) = ξ i :=
    (EuclideanSpace.inner_single_right i (1 : ℝ) ξ).trans (by simp)
  rw [e, Real.fourier_fderiv hi hd hf', VectorFourier.fourierSMulRight_apply]
  refine (congrArg (fun r : ℝ => -(2 * (Real.pi : ℂ) * Complex.I) • (r • 𝓕 u ξ))
    (congrArg Neg.neg hin)).trans ?_
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
  ring

private lemma pd_mem_aux {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) (i : Fin d) :
    pd i u ∈ testFunctions (univ : Set (E d)) := by
  obtain ⟨hs, hc, -⟩ := hu
  have hs' : ContDiff ℝ ∞ (fderiv ℝ u) :=
    hs.fderiv_right (by first | exact le_rfl | simp | exact mod_cast le_top)
  have a : ContDiff ℝ ∞ (pd i u) := hs'.clm_apply contDiff_const
  have b : HasCompactSupport (pd i u) := hc.fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))
  have c : ContDiff ℝ ∞ (pd i u) ∧ HasCompactSupport (pd i u) ∧
      tsupport (pd i u) ⊆ (univ : Set (E d)) := ⟨a, b, subset_univ _⟩
  exact c

private lemma memLp_aux {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    Integrable u ∧ MemLp u 2 := by
  obtain ⟨hs, hc, -⟩ := hu
  exact ⟨hs.continuous.integrable_of_hasCompactSupport hc,
    hs.continuous.memLp_of_hasCompactSupport hc⟩

theorem mass_eq {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    Integrable (fun ξ => ‖𝓕 u ξ‖ ^ 2) ∧ mass u = ∫ ξ, ‖𝓕 u ξ‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := memLp_aux hu
  have h := plancherel h1 h2
  exact ⟨(memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).1 h.1, h.2.symm⟩

private lemma kin_mul_aux {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) (ξ : E d) :
    kin ξ * ‖𝓕 u ξ‖ ^ 2 = ∑ i, ‖𝓕 (pd i u) ξ‖ ^ 2 := by
  have hterm : ∀ i, ‖𝓕 (pd i u) ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * (ξ i) ^ 2 * ‖𝓕 u ξ‖ ^ 2 := by
    intro i
    have hc : (2 * (Real.pi : ℂ) * ((ξ i : ℝ) : ℂ) * Complex.I)
        = ((2 * Real.pi * ξ i : ℝ) : ℂ) * Complex.I := by
      push_cast <;> ring
    rw [fourier_pd hu i ξ, hc, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hk : kin ξ = (2 * Real.pi) ^ 2 * ∑ i, (ξ i) ^ 2 := by
    unfold kin
    rw [← EuclideanSpace.real_norm_sq_eq]
    ring
  simp only [hterm]
  rw [hk, Finset.mul_sum, Finset.sum_mul]

theorem energy_eq {u : E d → ℂ} (hu : u ∈ testFunctions (univ : Set (E d))) :
    Integrable (fun ξ => kin ξ * ‖𝓕 u ξ‖ ^ 2) ∧ energy u = ∫ ξ, kin ξ * ‖𝓕 u ξ‖ ^ 2 := by
  have hfun : (fun ξ : E d => kin ξ * ‖𝓕 u ξ‖ ^ 2) = fun ξ => ∑ i, ‖𝓕 (pd i u) ξ‖ ^ 2 :=
    funext (kin_mul_aux hu)
  have hint : ∀ i, Integrable (fun ξ : E d => ‖𝓕 (pd i u) ξ‖ ^ 2) :=
    fun i => (mass_eq (pd_mem_aux hu i)).1
  have hint' : ∀ i, Integrable (fun x : E d => ‖pd i u x‖ ^ 2) := fun i =>
    (memLp_two_iff_integrable_sq_norm (memLp_aux (pd_mem_aux hu i)).2.aestronglyMeasurable).1
      (memLp_aux (pd_mem_aux hu i)).2
  have hE : energy u = ∑ i, mass (pd i u) := by
    unfold energy gradSq mass
    exact integral_finsetSum _ (fun i _ => hint' i)
  rw [hfun]
  refine ⟨integrable_finsetSum _ (fun i _ => hint i), ?_⟩
  rw [hE, integral_finsetSum _ (fun i _ => hint i)]
  exact Finset.sum_congr rfl (fun i _ => (mass_eq (pd_mem_aux hu i)).2)

end OptimalBalls

end
