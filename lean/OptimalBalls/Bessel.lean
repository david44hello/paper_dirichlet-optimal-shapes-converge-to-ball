-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Plancherel

/-! # Finite Bessel families of test functions and the inequality of Berezin, Li and Yau -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- A finite Bessel family of test functions in `Ω`: `Γ = ∑_l |G_l⟩⟨G_l|` satisfies `0 ≤ Γ ≤ 1`. -/
structure IsBessel (Ω : Set (E d)) {ι : Type} [Fintype ι] (G : ι → E d → ℂ) : Prop where
  mem : ∀ l, G l ∈ testFunctions Ω
  bessel : ∀ h : E d → ℂ, MemLp h 2 → ∑ l, ‖ip (G l) h‖ ^ 2 ≤ ∫ x, ‖h x‖ ^ 2

private lemma tf_memLp {Ω : Set (E d)} {u : E d → ℂ} (hu : u ∈ testFunctions Ω) :
    MemLp u 2 := by
  obtain ⟨h1, h2, _⟩ := hu
  exact h1.continuous.memLp_of_hasCompactSupport h2

private lemma tf_univ {Ω : Set (E d)} {u : E d → ℂ} (hu : u ∈ testFunctions Ω) :
    u ∈ testFunctions (univ : Set (E d)) := by
  obtain ⟨h1, h2, _⟩ := hu
  exact ⟨h1, h2, subset_univ _⟩

private lemma inner_toLp_eq_ip {u h : E d → ℂ} (hu : MemLp u 2) (hh : MemLp h 2) :
    inner ℂ (hu.toLp u) (hh.toLp h) = ip u h := by
  rw [MeasureTheory.L2.inner_def]
  unfold ip
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  exact RCLike.inner_apply' _ _

private lemma ip_self (h : E d → ℂ) : ip h h = (((∫ x, ‖h x‖ ^ 2) : ℝ) : ℂ) := by
  unfold ip
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun x : E d => ‖h x‖ ^ 2))
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (starRingEnd ℂ) (h x) * h x = ((‖h x‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.conj_mul', Complex.ofReal_pow]

private lemma norm_toLp_sq {h : E d → ℂ} (hh : MemLp h 2) :
    ‖hh.toLp h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
  have h1 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hh.toLp h)).symm.trans
    ((inner_toLp_eq_ip hh hh).trans (ip_self h))
  have h2 : ((‖hh.toLp h‖ ^ 2 : ℝ) : ℂ) = (((∫ x, ‖h x‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact h1
  exact Complex.ofReal_injective h2

/-- An orthonormal family is a Bessel family. -/
theorem isBessel_of_orthonormal {Ω : Set (E d)} {ι : Type} [Fintype ι] {G : ι → E d → ℂ}
    (hmem : ∀ l, G l ∈ testFunctions Ω) (horth : ∀ k l, ip (G k) (G l) = Set.indicator {k} (fun _ => 1) l) :
    IsBessel Ω G := by
  classical
  refine ⟨hmem, fun h hh => ?_⟩
  have hL : ∀ l, MemLp (G l) 2 := fun l => tf_memLp (hmem l)
  have ho : Orthonormal ℂ (fun l => (hL l).toLp (G l)) := by
    rw [orthonormal_iff_ite]
    intro i j
    refine ((inner_toLp_eq_ip (hL i) (hL j)).trans (horth i j)).trans ?_
    by_cases hij : i = j
    · subst hij
      simp
    · have hj : j ∉ ({i} : Set ι) := fun hj => hij (Set.mem_singleton_iff.1 hj).symm
      rw [Set.indicator_of_notMem hj]
      simp [hij]
  have hb := ho.sum_inner_products_le (x := hh.toLp h) (s := Finset.univ)
  refine le_trans (le_of_eq ?_) (hb.trans (norm_toLp_sq hh).le)
  refine Finset.sum_congr rfl fun l _ => ?_
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (inner_toLp_eq_ip (hL l) hh).symm

/-- The momentum density of a Bessel family is at most the volume of `Ω`. -/
theorem IsBessel.momentum_le {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι]
    {G : ι → E d → ℂ} (hG : IsBessel Ω G) (ξ : E d) : ∑ l, ‖𝓕 (G l) ξ‖ ^ 2 ≤ volume.real Ω := by
  obtain ⟨e, he⟩ : ∃ e : E d → ℂ, ∀ x, e x =
      Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) := ⟨_, fun _ => rfl⟩
  have hec : Continuous e := by
    have h0 : e = fun x => Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) :=
      funext he
    rw [h0]
    first
      | fun_prop
      | exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  have he1 : ∀ x, ‖e x‖ = 1 := by
    intro x
    rw [he]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcc : Continuous fun x => (starRingEnd ℂ) (e x) := Complex.continuous_conj.comp hec
  obtain ⟨H, hH⟩ : ∃ H : E d → ℂ, H = Ω.indicator (fun x => (starRingEnd ℂ) (e x)) := ⟨_, rfl⟩
  have hHL : MemLp H 2 := by
    rw [hH, memLp_indicator_iff_restrict hΩ.nullMeasurableSet]
    haveI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hvol
    refine MemLp.of_bound hcc.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_conj, he1]
  have hint : ∫ x, ‖H x‖ ^ 2 = volume.real Ω := by
    refine Eq.trans ?_ (integral_indicator_one hΩ)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ‖H x‖ ^ 2 = Ω.indicator 1 x
    rw [hH]
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Complex.norm_conj, he1]
      simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  have key : ∀ l, ip (G l) H = (starRingEnd ℂ) (𝓕 (G l) ξ) := by
    intro l
    obtain ⟨_, _, hs⟩ := hG.mem l
    rw [Real.fourier_eq']
    unfold ip
    refine Eq.trans ?_ (integral_conj (𝕜 := ℂ))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (starRingEnd ℂ) (G l x) * H x = (starRingEnd ℂ)
      (Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) • G l x)
    rw [← he x, smul_eq_mul, map_mul, hH]
    by_cases hx : x ∈ Ω
    · rw [Set.indicator_of_mem hx]
      exact mul_comm _ _
    · have h0 : G l x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
      rw [h0, map_zero, zero_mul, mul_zero]
  calc ∑ l, ‖𝓕 (G l) ξ‖ ^ 2 = ∑ l, ‖ip (G l) H‖ ^ 2 :=
        Finset.sum_congr rfl fun l _ => by rw [key l, Complex.norm_conj]
    _ ≤ ∫ x, ‖H x‖ ^ 2 := hG.bessel H hHL
    _ = volume.real Ω := hint

private lemma sea_integrable (θ : ℝ) : Integrable (fun ξ : E d => max (θ - kin ξ) 0) := by
  have hc : Continuous (fun ξ : E d => max (θ - kin ξ) 0) := by
    unfold kin
    fun_prop
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E d) (|θ| + 1)) fun ξ hξ => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  refine max_eq_right ?_
  unfold kin
  have hp : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have ht : θ ≤ |θ| := le_abs_self θ
  have ha : 0 ≤ |θ| := abs_nonneg θ
  have hx1 : 1 ≤ ‖ξ‖ := by linarith
  have hx0 : 0 ≤ ‖ξ‖ := by linarith
  have h0 : 0 ≤ (Real.pi - 2) * ‖ξ‖ := mul_nonneg (by linarith) hx0
  have h1 : ‖ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by nlinarith
  have h2 : ‖ξ‖ * ‖ξ‖ ≤ (2 * Real.pi * ‖ξ‖) * (2 * Real.pi * ‖ξ‖) := mul_self_le_mul_self hx0 h1
  have h3 : ‖ξ‖ * 1 ≤ ‖ξ‖ * ‖ξ‖ := mul_le_mul_of_nonneg_left hx1 hx0
  rw [pow_two]
  linarith

/-- The inequality of Berezin, Li and Yau for finite families. -/
theorem IsBessel.trace_le {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι]
    {G : ι → E d → ℂ} (hG : IsBessel Ω G) (θ : ℝ) :
    ∑ l, (θ * mass (G l) - energy (G l)) ≤ seaEnergy d θ * volume.real Ω := by
  have hu : ∀ l, G l ∈ testFunctions (univ : Set (E d)) := fun l => tf_univ (hG.mem l)
  have hi : ∀ l, Integrable (fun ξ : E d => (θ - kin ξ) * ‖𝓕 (G l) ξ‖ ^ 2) := by
    intro l
    have h := ((mass_eq (hu l)).1.const_mul θ).sub (energy_eq (hu l)).1
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    show θ * ‖𝓕 (G l) ξ‖ ^ 2 - kin ξ * ‖𝓕 (G l) ξ‖ ^ 2 = (θ - kin ξ) * ‖𝓕 (G l) ξ‖ ^ 2
    ring
  have he : ∀ l, θ * mass (G l) - energy (G l) = ∫ ξ : E d, (θ - kin ξ) * ‖𝓕 (G l) ξ‖ ^ 2 := by
    intro l
    have hs := integral_sub ((mass_eq (hu l)).1.const_mul θ) (energy_eq (hu l)).1
    have hc := integral_const_mul (μ := volume) θ (fun ξ : E d => ‖𝓕 (G l) ξ‖ ^ 2)
    rw [(mass_eq (hu l)).2, (energy_eq (hu l)).2]
    refine ((congrArg (fun t : ℝ => t - ∫ ξ : E d, kin ξ * ‖𝓕 (G l) ξ‖ ^ 2) hc.symm).trans
      hs.symm).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    show θ * ‖𝓕 (G l) ξ‖ ^ 2 - kin ξ * ‖𝓕 (G l) ξ‖ ^ 2 = (θ - kin ξ) * ‖𝓕 (G l) ξ‖ ^ 2
    ring
  have hsum : Integrable (fun ξ : E d => ∑ l, (θ - kin ξ) * ‖𝓕 (G l) ξ‖ ^ 2) := by
    first
      | exact integrable_finsetSum _ fun l _ => hi l
      | exact integrable_finset_sum _ fun l _ => hi l
  have hpt : ∀ ξ : E d, ∑ l, (θ - kin ξ) * ‖𝓕 (G l) ξ‖ ^ 2 ≤ max (θ - kin ξ) 0 * volume.real Ω := by
    intro ξ
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun l _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hG.momentum_le hΩ hvol ξ) (le_max_right _ _))
  calc ∑ l, (θ * mass (G l) - energy (G l))
      = ∑ l, ∫ ξ : E d, (θ - kin ξ) * ‖𝓕 (G l) ξ‖ ^ 2 := Finset.sum_congr rfl fun l _ => he l
    _ = ∫ ξ : E d, ∑ l, (θ - kin ξ) * ‖𝓕 (G l) ξ‖ ^ 2 :=
        (integral_finsetSum _ fun l _ => hi l).symm
    _ ≤ ∫ ξ : E d, max (θ - kin ξ) 0 * volume.real Ω :=
        integral_mono hsum ((sea_integrable θ).mul_const _) hpt
    _ = seaEnergy d θ * volume.real Ω := integral_mul_const _ _

theorem eigenvalue_nonneg (Ω : Set (E d)) (k : ℕ) : 0 ≤ dirichletEigenvalue Ω k := by
  unfold dirichletEigenvalue
  refine Real.sInf_nonneg ?_
  rintro m ⟨V, hV, hfin, hle⟩
  have hne : V ≠ ⊥ := by
    intro h
    rw [h] at hfin
    simp at hfin
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hu0
  obtain ⟨h1, h2, _⟩ := hV hu
  have hcu : Continuous u := h1.continuous
  have hcs : HasCompactSupport (fun y => ‖u y‖ ^ 2) :=
    h2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  have hm : 0 < mass u :=
    Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume)
      (f := fun y => ‖u y‖ ^ 2) (x := x) (hcu.norm.pow 2) hcs
      (fun y => sq_nonneg ‖u y‖) (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
  have hg : ∀ y, 0 ≤ gradSq u y := by
    intro y
    unfold gradSq
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hen : 0 ≤ energy u := integral_nonneg hg
  by_contra hneg
  have h3 := mul_neg_of_neg_of_pos (not_le.1 hneg) hm
  have h4 := hle u hu
  linarith

end OptimalBalls

end
