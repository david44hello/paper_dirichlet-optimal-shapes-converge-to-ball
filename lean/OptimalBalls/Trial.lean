-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Eigenvalues

/-! # The variational principle for a finite family together with a localized Fermi sea -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

set_option quotPrecheck false
local notation "Se(" t ")" => {ξ : E d | kin ξ < t}
local notation "Vs(" t ")" => (volume : Measure (E d)).restrict {ξ : E d | kin ξ < t}
local notation "ei(" i ")" => EuclideanSpace.single i (1 : ℝ)
local notation "tp" => 2 * Real.pi
local notation "cx" => Complex.exp
local notation "Ci" => Complex.I
local notation "CD" f:max => ContDiff ℝ ∞ f
local notation "HC" f:max => HasCompactSupport f
local notation "SF" => SimpleFunc (E d) (E d)
local notation "cj" => starRingEnd ℂ
local notation "K2(" R ", " P ", " h ")" => (2 * Real.pi * R) ^ 2 * (mass P * ∫ x, ‖h x‖ ^ 2)

private theorem t_ml {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c :=
 mul_le_mul_of_nonneg_left h ha
private theorem t_mr {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a :=
 mul_le_mul_of_nonneg_right h ha
private theorem t_kin_nonneg (ξ : E d) : 0 ≤ kin ξ := sq_nonneg _
private theorem t_kin_cont : Continuous (fun ξ : E d => kin ξ) := by
 have h : Continuous (fun ξ : E d => (tp*‖ξ‖)^2) :=
  (continuous_const.mul continuous_norm).pow 2
 exact h
private theorem t_real_aux {p x t : ℝ} (hp : 3 < p) (hx : 0 ≤ x) (h : (2*p*x)^2 < t) :
  x ≤ t + 1 := by
 have h1 : x ≤ 2*p*x := by nlinarith
 nlinarith [sq_nonneg (2*p*x - 1)]
private theorem t_norm_le {τ : ℝ} {ξ : E d} (h : kin ξ < τ) : ‖ξ‖ ≤ τ + 1 :=
 t_real_aux Real.pi_gt_three (norm_nonneg ξ) h
private theorem t_meas (τ : ℝ) : MeasurableSet Se(τ) :=
 (isOpen_lt t_kin_cont continuous_const).measurableSet
private theorem t_ne_top (τ : ℝ) : volume Se(τ) ≠ ⊤ := by
 have hsub : Se(τ) ⊆ Metric.closedBall 0 (τ + 1) := by
  intro ξ h
  have h' : kin ξ < τ := h
  exact mem_closedBall_zero_iff.2 (t_norm_le h')
 exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
private theorem t_fin (τ : ℝ) : IsFiniteMeasure ((volume : Measure (E d)).restrict Se(τ)) :=
 isFiniteMeasure_restrict.2 (t_ne_top τ)
private theorem t_ic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure (E d)}
  {f g : E d → F} (h : ∀ x, f x = g x) : ∫ x, f x ∂μ = ∫ x, g x ∂μ :=
 integral_congr_ae (ae_of_all _ h)
private theorem t_kin_int (τ : ℝ) :
  Integrable (fun ξ : E d => kin ξ) Vs(τ) := by
 haveI := t_fin (d := d) τ
 refine Integrable.of_bound t_kin_cont.aestronglyMeasurable τ ?_
 refine (ae_restrict_mem (t_meas τ)).mono fun ξ h => ?_
 have h' : kin ξ < τ := h
 rw [Real.norm_of_nonneg (t_kin_nonneg ξ)]
 exact h'.le

theorem seaEnergy_eq (θ : ℝ) (hθ : 0 ≤ θ) : seaEnergy d θ = θ * seaDensity d θ - seaKinetic d θ := by
 haveI := t_fin (d := d) θ
 have h1 : ∀ ξ : E d, max (θ - kin ξ) 0
   = Se(θ).indicator (fun ξ => θ - kin ξ) ξ := by
  intro ξ
  by_cases h : kin ξ < θ
  ·have hm : ξ ∈ Se(θ) := h
   rw [Set.indicator_of_mem hm, max_eq_left (by linarith)]
  ·have hm : ξ ∉ Se(θ) := h
   rw [Set.indicator_of_notMem hm, max_eq_right (by linarith [not_lt.1 h])]
 have h2 : ∫ ξ in Se(θ), (θ - kin ξ)
   = (∫ _ξ in Se(θ), θ) - ∫ ξ in Se(θ), kin ξ :=
  integral_sub (integrable_const θ) (t_kin_int θ)
 have h3 : ∫ _ξ in Se(θ), θ = volume.real Se(θ)*θ := by
  rw [setIntegral_const, smul_eq_mul]
 calc seaEnergy d θ
   = ∫ ξ : E d, Se(θ).indicator (fun ξ => θ - kin ξ) ξ :=
    t_ic h1
  _ = ∫ ξ in Se(θ), (θ - kin ξ) := integral_indicator (t_meas θ)
  _ = volume.real Se(θ)*θ - ∫ ξ in Se(θ), kin ξ := by
    rw [h2, h3]
  _ = θ*seaDensity d θ - seaKinetic d θ := by
    unfold seaDensity seaKinetic
    ring
private theorem t_ip_smul (a : ℝ) (u h : E d → ℂ) :
  ‖ip ((a : ℂ) • u) h‖^2 = a^2*‖ip u h‖^2 := by
 have h1 : ip ((a : ℂ) • u) h = (a : ℂ)*ip u h := by
  have h2 : ∀ x, cj (((a : ℂ) • u) x)*h x
    = (a : ℂ)*(cj (u x)*h x) := by
   intro x
   rw [Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_assoc]
  calc ip ((a : ℂ) • u) h = ∫ x, (a : ℂ)*(cj (u x)*h x) :=
     t_ic h2
   _ = (a : ℂ)*ip u h := integral_const_mul _ _
 rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
private theorem t_norm_smul (a : ℝ) (z : ℂ) : ‖(a : ℂ) • z‖^2 = a^2*‖z‖^2 := by
 rw [smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
private theorem t_mass_smul (a : ℝ) (u : E d → ℂ) : mass ((a : ℂ) • u) = a^2*mass u := by
 calc mass ((a : ℂ) • u) = ∫ x, a^2*‖u x‖^2 :=
    t_ic (fun x => t_norm_smul a (u x))
  _ = a^2*mass u := integral_const_mul _ _
private theorem t_energy_smul (a : ℝ) {u : E d → ℂ} (hu : Differentiable ℝ u) :
  energy ((a : ℂ) • u) = a^2*energy u := by
 have h1 : ∀ x, gradSq ((a : ℂ) • u) x = a^2*gradSq u x := by
  intro x
  unfold gradSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : pd i ((a : ℂ) • u) x = (a : ℂ) • pd i u x := by
   unfold pd
   rw [fderiv_const_smul (hu x)]
   rfl
  rw [h2, t_norm_smul]
 calc energy ((a : ℂ) • u) = ∫ x, a^2*gradSq u x := t_ic h1
  _ = a^2*energy u := integral_const_mul _ _
private theorem t_sq_int {F : Type*} [NormedAddCommGroup F] {f : E d → F} (hf : Continuous f)
  (hs : HC f) : Integrable (fun x => ‖f x‖^2) := by
 have hs' : HC (fun x => ‖f x‖^2) := by
  refine hs.mono fun x hx => ?_
  have hx' : ‖f x‖^2 ≠ 0 := hx
  have hx2 : f x ≠ 0 := fun h0 => hx' (by simp [h0])
  exact hx2
 exact (hf.norm.pow 2).integrable_of_hasCompactSupport hs'
private theorem t_sqi {F : Type*} [NormedAddCommGroup F] {f : E d → F}
  (hf : MemLp f 2) : Integrable (fun x => ‖f x‖^2) :=
 (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
private theorem t_memLp {F : Type*} [NormedAddCommGroup F] {f : E d → F} (hf : Continuous f)
  (hs : HC f) : MemLp f 2 :=
 (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 (t_sq_int hf hs)
private theorem t_int_mul {F F' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup F']
  {u : E d → F} {h : E d → F'} (hu : MemLp u 2) (hh : MemLp h 2) :
  Integrable (fun x => ‖u x‖*‖h x‖) := by
 have hi : Integrable (fun x => ‖u x‖^2 + ‖h x‖^2) :=
  (t_sqi hu).add (t_sqi hh)
 refine hi.mono' (hu.aestronglyMeasurable.norm.mul hh.aestronglyMeasurable.norm) (ae_of_all _ fun x => ?_)
 have h0 : 0 ≤ ‖u x‖*‖h x‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
 have h1 : ‖u x‖*‖h x‖ ≤ ‖u x‖^2 + ‖h x‖^2 := by
  nlinarith [sq_nonneg (‖u x‖ - ‖h x‖), sq_nonneg ‖u x‖, sq_nonneg ‖h x‖]
 exact (Real.norm_of_nonneg h0).le.trans h1
private theorem t_cs {f g : E d → ℝ} (hf : Integrable (fun x => f x^2))
  (hg : Integrable (fun x => g x^2)) (hfg : Integrable (fun x => f x*g x)) :
  (∫ x, f x*g x)^2 ≤ (∫ x, f x^2)*∫ x, g x^2 := by
 have h : ∀ t : ℝ, 0 ≤ (∫ x, f x^2)*(t*t) + (-2*∫ x, f x*g x)*t + ∫ x, g x^2 := by
  intro t
  have h1 : 0 ≤ ∫ x, (t*f x - g x)^2 := integral_nonneg fun x => sq_nonneg _
  have e : ∀ x, (t*f x - g x)^2 = (t^2*f x^2 - 2*t*(f x*g x)) + g x^2 :=
   fun x => by ring
  have i1 : Integrable (fun x => t^2*f x^2) := hf.const_mul _
  have i2 : Integrable (fun x => 2*t*(f x*g x)) := hfg.const_mul _
  have i3 : Integrable (fun x => t^2*f x^2 - 2*t*(f x*g x)) := i1.sub i2
  have h2 : ∫ x, (t*f x - g x)^2
    = t^2*(∫ x, f x^2) - 2*t*(∫ x, f x*g x) + ∫ x, g x^2 := by
   calc ∫ x, (t*f x - g x)^2
     = ∫ x, ((t^2*f x^2 - 2*t*(f x*g x)) + g x^2) :=
      t_ic e
    _ = (∫ x, (t^2*f x^2 - 2*t*(f x*g x))) + ∫ x, g x^2 := integral_add i3 hg
    _ = _ := by rw [integral_sub i1 i2, integral_const_mul, integral_const_mul]
  rw [h2] at h1
  nlinarith [h1]
 have h3 := discrim_le_zero h
 unfold discrim at h3
 linarith
private def W (Ψ : E d → ℝ) (ξ x : E d) : ℂ :=
 (Ψ x : ℂ)*cx (((tp*inner ℝ x ξ : ℝ) : ℂ)*Ci)
private theorem t_wcd {Ψ : E d → ℝ} (hΨ : CD Ψ) (ξ : E d) :
  CD (W Ψ ξ) := by
 have h1 : CD (fun x => (Ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hΨ
 have h3 : CD (fun x : E d => tp*inner ℝ x ξ) :=
  contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
 have h4 : CD (fun x : E d => ((tp*inner ℝ x ξ : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp h3
 have h5 : CD (fun x : E d =>
   cx (((tp*inner ℝ x ξ : ℝ) : ℂ)*Ci)) :=
  (h4.mul contDiff_const).cexp
 exact h1.mul h5
private theorem t_wsu (Ψ : E d → ℝ) (ξ : E d) :
  Function.support (W Ψ ξ) ⊆ Function.support Ψ := by
 intro x hx
 have hx' : W Ψ ξ x ≠ 0 := hx
 have h : Ψ x ≠ 0 := by
  intro h0
  apply hx'
  unfold W
  rw [h0, Complex.ofReal_zero, zero_mul]
 exact h
private theorem t_wave_mem {Ω : Set (E d)} {Ψ : E d → ℝ} (hΨ : CD Ψ)
  (hΨc : HC Ψ) (hΨs : tsupport Ψ ⊆ Ω) (ξ : E d) : W Ψ ξ ∈ testFunctions Ω := by
 have h : CD (W Ψ ξ) ∧ HC (W Ψ ξ) ∧ tsupport (W Ψ ξ) ⊆ Ω :=
  ⟨t_wcd hΨ ξ, hΨc.mono (t_wsu Ψ ξ),
   (closure_mono (t_wsu Ψ ξ)).trans hΨs⟩
 exact h
private theorem t_wave_norm (Ψ : E d → ℝ) (ξ x : E d) : ‖W Ψ ξ x‖ = ‖Ψ x‖ := by
 unfold W
 rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
private theorem t_wave_mass (Ψ : E d → ℝ) (ξ : E d) : mass (W Ψ ξ) = mass Ψ := by
 have h : ∀ x, ‖W Ψ ξ x‖^2 = ‖Ψ x‖^2 := fun x => by rw [t_wave_norm]
 exact t_ic h
private theorem t_wave_pd {Ψ : E d → ℝ} (hΨ : CD Ψ) (ξ x : E d) (i : Fin d) :
  ‖pd i (W Ψ ξ) x‖^2 = ‖pd i Ψ x‖^2 + (tp*ξ i)^2*Ψ x^2 := by
 have hdΨ : HasDerivAt (fun t : ℝ => Ψ (x + t • ei(i))) (pd i Ψ x) 0 :=
  ((hΨ.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt _
 have hL : HasDerivAt (fun t : ℝ => W Ψ ξ (x + t • ei(i)))
   (pd i (W Ψ ξ) x) 0 :=
  (((t_wcd hΨ ξ).differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt _
 have hin : HasDerivAt
   (fun t : ℝ => tp*inner ℝ (x + t • ei(i)) ξ)
   (tp*ξ i) 0 := by
  have h : (fun t : ℝ => tp*inner ℝ (x + t • ei(i)) ξ)
    = fun t : ℝ => tp*inner ℝ x ξ + t*(tp*ξ i) := by
   funext t
   rw [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul]
   ring
  have h5 := ((hasDerivAt_id (0 : ℝ)).mul_const (tp*ξ i)).const_add
   (tp*inner ℝ x ξ)
  rw [one_mul] at h5
  rw [h]
  exact h5
 have h0 : x + (0 : ℝ) • ei(i) = x := by rw [zero_smul, add_zero]
 have hw := hdΨ.ofReal_comp.mul ((hin.ofReal_comp.mul_const Ci).cexp)
 have key : pd i (W Ψ ξ) x
   = (((pd i Ψ x : ℝ) : ℂ) + ((tp*ξ i*Ψ x : ℝ) : ℂ)*Ci)
   *cx (((tp*inner ℝ x ξ : ℝ) : ℂ)*Ci) := by
  refine (hL.unique hw).trans ?_
  simp only [h0]
  push_cast
  ring
 rw [key, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.sq_norm,
  Complex.normSq_add_mul_I, Real.norm_eq_abs, sq_abs]
 ring
private theorem t_wave_gradSq {Ψ : E d → ℝ} (hΨ : CD Ψ) (ξ x : E d) :
  gradSq (W Ψ ξ) x = gradSq Ψ x + kin ξ*‖Ψ x‖^2 := by
 have h1 : ∑ i, (tp*ξ i)^2 = kin ξ := by
  have h2 : kin ξ = (tp)^2*‖ξ‖^2 := mul_pow _ _ _
  rw [h2, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_pow _ _ _
 calc gradSq (W Ψ ξ) x
   = ∑ i, (‖pd i Ψ x‖^2 + (tp*ξ i)^2*Ψ x^2) :=
    Finset.sum_congr rfl fun i _ => t_wave_pd hΨ ξ x i
  _ = gradSq Ψ x + (∑ i, (tp*ξ i)^2)*Ψ x^2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl
  _ = gradSq Ψ x + kin ξ*‖Ψ x‖^2 := by rw [h1, Real.norm_eq_abs, sq_abs]
private theorem t_gradSq_int {Ψ : E d → ℝ} (hΨ : CD Ψ) (hΨc : HC Ψ) :
  Integrable (fun x => gradSq Ψ x) := by
 have h : Integrable (fun x => ∑ i, ‖pd i Ψ x‖^2) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have hc : Continuous (fun x => pd i Ψ x) :=
   (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HC (fun x => pd i Ψ x) :=
   hΨc.fderiv_apply (𝕜 := ℝ) ei(i)
  exact t_sq_int hc hs
 exact h
private theorem t_wave_energy {Ψ : E d → ℝ} (hΨ : CD Ψ) (hΨc : HC Ψ)
  (ξ : E d) : energy (W Ψ ξ) = energy Ψ + kin ξ*mass Ψ := by
 have i2 : Integrable (fun x => kin ξ*‖Ψ x‖^2) := (t_sq_int hΨ.continuous hΨc).const_mul _
 calc energy (W Ψ ξ) = ∫ x, (gradSq Ψ x + kin ξ*‖Ψ x‖^2) :=
    t_ic (fun x => t_wave_gradSq hΨ ξ x)
  _ = (∫ x, gradSq Ψ x) + ∫ x, kin ξ*‖Ψ x‖^2 := integral_add (t_gradSq_int hΨ hΨc) i2
  _ = energy Ψ + kin ξ*mass Ψ := by
    rw [integral_const_mul]
    rfl
private theorem t_wave_ip (Ψ : E d → ℝ) (ξ : E d) (h : E d → ℂ) :
  ip (W Ψ ξ) h = 𝓕 (fun x => (Ψ x : ℂ)*h x) ξ := by
 rw [Real.fourier_eq']
 have hx : ∀ x : E d, cj (W Ψ ξ x)*h x
   = cx (((-2*Real.pi*inner ℝ x ξ : ℝ) : ℂ)*Ci) • ((Ψ x : ℂ)*h x) := by
  intro x
  have h1 : cj (cx (((tp*inner ℝ x ξ : ℝ) : ℂ)*Ci))
    = cx (((-2*Real.pi*inner ℝ x ξ : ℝ) : ℂ)*Ci) := by
   rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
   congr 1
   push_cast
   ring
  unfold W
  rw [map_mul, Complex.conj_ofReal, h1, smul_eq_mul]
  ring
 exact t_ic hx
private theorem t_exp_sub (a b : ℝ) :
  ‖cx ((a : ℂ)*Ci) - cx ((b : ℂ)*Ci)‖ ≤ |a - b| := by
 have h1 : cx ((a : ℂ)*Ci)
   = cx ((b : ℂ)*Ci)*cx (Ci*((a - b : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
 have h : cx ((a : ℂ)*Ci) - cx ((b : ℂ)*Ci)
   = cx ((b : ℂ)*Ci)*(cx (Ci*((a - b : ℝ) : ℂ)) - 1) := by
  rw [h1, mul_sub, mul_one]
 rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
 exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)
private theorem t_wave_sub {Ψ : E d → ℝ} {R : ℝ} (hR : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ R) (ξ η x : E d) :
  ‖W Ψ ξ x - W Ψ η x‖ ≤ tp*R*‖ξ - η‖*‖Ψ x‖ := by
 by_cases h0 : Ψ x = 0
 ·have h1 : ∀ ζ, W Ψ ζ x = 0 := by
   intro ζ
   unfold W
   rw [h0, Complex.ofReal_zero, zero_mul]
  rw [h1, h1, h0, sub_zero, norm_zero, norm_zero, mul_zero]
 ·have h1 : |inner ℝ x (ξ - η)| ≤ ‖x‖*‖ξ - η‖ := abs_real_inner_le_norm _ _
  have h2 : ‖x‖*‖ξ - η‖ ≤ R*‖ξ - η‖ := t_mr (hR x h0) (norm_nonneg _)
  have h3 : |tp*inner ℝ x ξ - tp*inner ℝ x η| ≤ tp*R*‖ξ - η‖ := by
   rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos Real.two_pi_pos, mul_assoc _ R]
   exact t_ml (h1.trans h2) Real.two_pi_pos.le
  unfold W
  rw [← mul_sub, norm_mul, Complex.norm_real, mul_comm ‖Ψ x‖]
  exact t_mr ((t_exp_sub _ _).trans h3) (norm_nonneg _)
private theorem t_ip_int {u h : E d → ℂ} (hu : MemLp u 2) (hh : MemLp h 2) :
  Integrable (fun x => cj (u x)*h x) := by
 refine (t_int_mul hu hh).mono'
  ((Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul hh.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
 exact (norm_mul_le _ _).trans_eq (by rw [Complex.norm_conj])
private theorem t_ip_sub {Ψ : E d → ℝ} (hΨ : CD Ψ) (hΨc : HC Ψ) {R : ℝ}
  (hR : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ R) {h : E d → ℂ} (hh : MemLp h 2) (ξ η : E d) :
  ‖ip (W Ψ ξ) h - ip (W Ψ η) h‖^2
   ≤ (tp*R*‖ξ - η‖)^2*(mass Ψ*∫ x, ‖h x‖^2) := by
 have hi : ∀ ζ, Integrable (fun x => cj (W Ψ ζ x)*h x) := fun ζ =>
  t_ip_int (t_memLp (t_wcd hΨ ζ).continuous (hΨc.mono (t_wsu Ψ ζ))) hh
 have hΨ2 : MemLp Ψ 2 := t_memLp hΨ.continuous hΨc
 have hn : Integrable (fun x => ‖Ψ x‖*‖h x‖) := t_int_mul hΨ2 hh
 have h1 : ‖ip (W Ψ ξ) h - ip (W Ψ η) h‖
   ≤ (tp*R*‖ξ - η‖)*∫ x, ‖Ψ x‖*‖h x‖ := by
  have e1 : ip (W Ψ ξ) h - ip (W Ψ η) h
    = ∫ x, (cj (W Ψ ξ x)*h x - cj (W Ψ η x)*h x) :=
   (integral_sub (hi ξ) (hi η)).symm
  have e2 : ∀ x, ‖cj (W Ψ ξ x)*h x - cj (W Ψ η x)*h x‖
    ≤ (tp*R*‖ξ - η‖)*(‖Ψ x‖*‖h x‖) := by
   intro x
   rw [← sub_mul, ← map_sub, norm_mul, Complex.norm_conj, ← mul_assoc]
   exact t_mr (t_wave_sub hR ξ η x) (norm_nonneg _)
  rw [e1]
  exact (norm_integral_le_of_norm_le (hn.const_mul _) (ae_of_all _ e2)).trans_eq
   (integral_const_mul _ _)
 have h2 : (∫ x, ‖Ψ x‖*‖h x‖)^2 ≤ mass Ψ*∫ x, ‖h x‖^2 :=
  t_cs (t_sqi hΨ2) (t_sqi hh) hn
 calc ‖ip (W Ψ ξ) h - ip (W Ψ η) h‖^2
   ≤ ((tp*R*‖ξ - η‖)*∫ x, ‖Ψ x‖*‖h x‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  _ = (tp*R*‖ξ - η‖)^2*(∫ x, ‖Ψ x‖*‖h x‖)^2 := mul_pow _ _ _
  _ ≤ _ := t_ml h2 (sq_nonneg _)
private theorem t_plancherel {Ψ : E d → ℝ} (hΨ : CD Ψ) (hΨc : HC Ψ)
  {h : E d → ℂ} (hh : MemLp h 2) :
  Integrable (fun ξ => ‖ip (W Ψ ξ) h‖^2) ∧ Integrable (fun x => Ψ x^2*‖h x‖^2) ∧
   ∫ ξ, ‖ip (W Ψ ξ) h‖^2 = ∫ x, Ψ x^2*‖h x‖^2 := by
 have hΨ2 : MemLp Ψ 2 := t_memLp hΨ.continuous hΨc
 have hcont : Continuous (fun x => (Ψ x : ℂ)) := Complex.continuous_ofReal.comp hΨ.continuous
 have hm : AEStronglyMeasurable (fun x => (Ψ x : ℂ)*h x) volume :=
  hcont.aestronglyMeasurable.mul hh.aestronglyMeasurable
 have hnorm : ∀ x, ‖(Ψ x : ℂ)*h x‖ = ‖Ψ x‖*‖h x‖ := fun x => by
  rw [norm_mul, Complex.norm_real]
 have g1 : Integrable (fun x => (Ψ x : ℂ)*h x) :=
  (t_int_mul hΨ2 hh).mono' hm (ae_of_all _ fun x => (hnorm x).le)
 obtain ⟨B, hB⟩ := hΨc.exists_bound_of_continuous hΨ.continuous
 have g2 : MemLp (fun x => (Ψ x : ℂ)*h x) 2 := by
  refine hh.of_le_mul (c := B) hm (ae_of_all _ fun x => ?_)
  exact (hnorm x).le.trans (t_mr (hB x) (norm_nonneg _))
 obtain ⟨p1, p2⟩ := plancherel g1 g2
 have e : ∀ x, ‖(Ψ x : ℂ)*h x‖^2 = Ψ x^2*‖h x‖^2 := fun x => by
  rw [hnorm, mul_pow, Real.norm_eq_abs, sq_abs]
 have e' : ∀ ξ, ‖𝓕 (fun x => (Ψ x : ℂ)*h x) ξ‖^2 = ‖ip (W Ψ ξ) h‖^2 := fun ξ => by
  rw [t_wave_ip]
 refine ⟨(t_sqi p1).congr (ae_of_all _ e'),
  (t_sqi g2).congr (ae_of_all _ e), ?_⟩
 calc ∫ ξ, ‖ip (W Ψ ξ) h‖^2 = ∫ ξ, ‖𝓕 (fun x => (Ψ x : ℂ)*h x) ξ‖^2 :=
    t_ic (fun ξ => (e' ξ).symm)
  _ = ∫ x, ‖(Ψ x : ℂ)*h x‖^2 := p2
  _ = ∫ x, Ψ x^2*‖h x‖^2 := t_ic e
private theorem t_simple {μ : Measure (E d)} [IsFiniteMeasure μ] (F : SF)
  (g : E d → ℝ) : Integrable (fun x => g (F x)) μ ∧
   ∫ x, g (F x) ∂μ = ∑ η ∈ F.range, μ.real (⇑F ⁻¹' {η})*g η := by
 classical
 have h : ∀ x, g (F x) = ∑ η ∈ F.range, (⇑F ⁻¹' {η}).indicator (fun _ => g η) x := by
  intro x
  refine ((Finset.sum_eq_single (F x) ?_ ?_).trans ?_).symm
  ·intro η _ hne
   have hx : x ∉ ⇑F ⁻¹' {η} := fun hx => by
    have hx' : F x = η := hx
    exact hne hx'.symm
   exact Set.indicator_of_notMem hx _
  ·intro hx
   exact absurd (F.mem_range_self x) hx
  ·have hx : x ∈ ⇑F ⁻¹' {F x} := Set.mem_singleton (F x)
   exact Set.indicator_of_mem hx _
 have hi : ∀ η ∈ F.range, Integrable (fun x => (⇑F ⁻¹' {η}).indicator (fun _ => g η) x) μ :=
  fun η _ => (integrable_const (g η)).indicator (F.measurableSet_fiber η)
 refine ⟨(integrable_finsetSum _ hi).congr (ae_of_all _ fun x => (h x).symm), ?_⟩
 calc ∫ x, g (F x) ∂μ = ∫ x, ∑ η ∈ F.range, (⇑F ⁻¹' {η}).indicator (fun _ => g η) x ∂μ :=
    t_ic h
  _ = ∑ η ∈ F.range, ∫ x, (⇑F ⁻¹' {η}).indicator (fun _ => g η) x ∂μ := integral_finsetSum _ hi
  _ = ∑ η ∈ F.range, μ.real (⇑F ⁻¹' {η})*g η := by
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [integral_indicator_const _ (F.measurableSet_fiber η), smul_eq_mul]
private theorem t_dist_int {τ : ℝ} (F : SF) (hF : ∀ ξ, kin (F ξ) < τ) :
  AEStronglyMeasurable (fun ξ => ‖F ξ - ξ‖^2) Vs(τ) ∧
  (∀ᵐ ξ ∂Vs(τ), ‖‖F ξ - ξ‖^2‖ ≤ (2*(τ + 1))^2) := by
 constructor
 ·exact ((F.measurable.sub measurable_id).norm.pow_const 2).aestronglyMeasurable
 ·refine (ae_restrict_mem (t_meas τ)).mono fun ξ h => ?_
  have h' : kin ξ < τ := h
  have h1 : ‖F ξ - ξ‖ ≤ 2*(τ + 1) := by
   have := norm_sub_le (F ξ) ξ
   linarith [t_norm_le (hF ξ), t_norm_le h']
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2
private theorem t_young {x y z η : ℝ} (hη : 0 < η) (hz : 0 ≤ z) (h : z ≤ x + y) :
  z^2 ≤ (1 + η)*x^2 + (1 + 1 / η)*y^2 := by
 have h1 : z^2 ≤ (x + y)^2 := pow_le_pow_left₀ hz h 2
 have h2 : (1 + η)*x^2 + (1 + 1 / η)*y^2 - (x + y)^2 = (η*x - y)^2 / η := by
  field_simp
  ring
 have h3 : 0 ≤ (η*x - y)^2 / η := div_nonneg (sq_nonneg _) hη.le
 linarith
private theorem t_sea_le {Ψ : E d → ℝ} (hΨ : CD Ψ) (hΨc : HC Ψ) {R : ℝ}
  (hR : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ R) {τ : ℝ} (F : SF) (hF : ∀ ξ, kin (F ξ) < τ)
  {η : ℝ} (hη : 0 < η) {h : E d → ℂ} (hh : MemLp h 2) :
  ∫ ξ in Se(τ), ‖ip (W Ψ (F ξ)) h‖^2
   ≤ (1 + η)*(∫ x, Ψ x^2*‖h x‖^2)
    + (1 + 1 / η)*(K2(R, Ψ, h)
    *∫ ξ in Se(τ), ‖F ξ - ξ‖^2) := by
 haveI := t_fin (d := d) τ
 obtain ⟨q1, _, q3⟩ := t_plancherel hΨ hΨc hh
 obtain ⟨hm, hb⟩ := t_dist_int F hF
 have i0 := (t_simple (μ := Vs(τ)) F
  (fun ζ => ‖ip (W Ψ ζ) h‖^2)).1
 have i1 : Integrable (fun ξ => ‖ip (W Ψ ξ) h‖^2) Vs(τ) := q1.integrableOn
 have i2 : Integrable (fun ξ => ‖F ξ - ξ‖^2) Vs(τ) :=
  Integrable.of_bound hm _ hb
 have j1 : Integrable (fun ξ => (1 + η)*‖ip (W Ψ ξ) h‖^2) Vs(τ) := i1.const_mul _
 have j2 : Integrable (fun ξ => ((1 + 1 / η)*K2(R, Ψ, h))
  *‖F ξ - ξ‖^2) Vs(τ) := i2.const_mul _
 have j3 : Integrable (fun ξ => (1 + η)*‖ip (W Ψ ξ) h‖^2
   + ((1 + 1 / η)*K2(R, Ψ, h))*‖F ξ - ξ‖^2) Vs(τ) := j1.add j2
 have hη' : 0 ≤ 1 + 1 / η := by positivity
 have hpt : ∀ ξ, ‖ip (W Ψ (F ξ)) h‖^2 ≤ (1 + η)*‖ip (W Ψ ξ) h‖^2
   + ((1 + 1 / η)*K2(R, Ψ, h))*‖F ξ - ξ‖^2 := by
  intro ξ
  have t1 : ‖ip (W Ψ (F ξ)) h‖
    ≤ ‖ip (W Ψ ξ) h‖ + ‖ip (W Ψ (F ξ)) h - ip (W Ψ ξ) h‖ := by
   have := norm_add_le (ip (W Ψ ξ) h) (ip (W Ψ (F ξ)) h - ip (W Ψ ξ) h)
   rwa [add_sub_cancel] at this
  have t2 := t_young hη (norm_nonneg _) t1
  have t3 := t_ml (t_ip_sub hΨ hΨc hR hh (F ξ) ξ) hη'
  refine t2.trans ((add_le_add le_rfl t3).trans_eq ?_)
  ring
 have hK : ∫ ξ in Se(τ), ‖ip (W Ψ ξ) h‖^2 ≤ ∫ x, Ψ x^2*‖h x‖^2 :=
  (setIntegral_le_integral q1 (ae_of_all _ fun ξ => sq_nonneg _)).trans_eq q3
 calc ∫ ξ in Se(τ), ‖ip (W Ψ (F ξ)) h‖^2
   ≤ ∫ ξ in Se(τ), ((1 + η)*‖ip (W Ψ ξ) h‖^2
    + ((1 + 1 / η)*K2(R, Ψ, h))*‖F ξ - ξ‖^2) :=
    integral_mono_ae i0 j3 (ae_of_all _ hpt)
  _ = (1 + η)*(∫ ξ in Se(τ), ‖ip (W Ψ ξ) h‖^2)
    + ((1 + 1 / η)*K2(R, Ψ, h))
    *∫ ξ in Se(τ), ‖F ξ - ξ‖^2 := by
    rw [integral_add j1 j2, integral_const_mul, integral_const_mul]
  _ ≤ (1 + η)*(∫ x, Ψ x^2*‖h x‖^2)
    + ((1 + 1 / η)*K2(R, Ψ, h))
    *∫ ξ in Se(τ), ‖F ξ - ξ‖^2 :=
    add_le_add (t_ml hK (by linarith)) le_rfl
  _ = _ := by ring
private theorem t_core {Ω : Set (E d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
  (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι] {G : ι → E d → ℂ} (hG : ∀ l, G l ∈ testFunctions Ω)
  {Ψ : E d → ℝ} (hΨ : CD Ψ) (hΨc : HC Ψ) (hΨs : tsupport Ψ ⊆ Ω)
  (hdom : ∀ h : E d → ℂ, MemLp h 2 → ∑ l, ‖ip (G l) h‖^2 ≤ ∫ x, (1 - Ψ x^2)*‖h x‖^2)
  (θ : ℝ) {τ R : ℝ} (hR : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ R) (F : SF)
  (hF : ∀ ξ, kin (F ξ) < τ) {η : ℝ} (hη : 0 < η) :
  ∑ l, (θ*mass (G l) - energy (G l))
   + (seaDensity d τ*(θ*mass Ψ - energy Ψ)
    - (∫ ξ in Se(τ), kin (F ξ))*mass Ψ)
   ≤ (1 + η + (1 + 1 / η)*(((tp*R)^2*mass Ψ)
    *∫ ξ in Se(τ), ‖F ξ - ξ‖^2))*rieszMean 1 Ω θ := by
 haveI := t_fin (d := d) τ
 have hmass : 0 ≤ mass Ψ := integral_nonneg fun x => sq_nonneg _
 have ha : 0 ≤ ∫ ξ in Se(τ), ‖F ξ - ξ‖^2 := integral_nonneg fun x => sq_nonneg _
 have hη' : 0 ≤ 1 + 1 / η := by positivity
 obtain ⟨A, hA⟩ : ∃ A, A = (1 + 1 / η)*(((tp*R)^2*mass Ψ)
    *∫ ξ in Se(τ), ‖F ξ - ξ‖^2) := ⟨_, rfl⟩
 have hA0 : 0 ≤ A := by
  rw [hA]
  exact mul_nonneg hη' (mul_nonneg (mul_nonneg (sq_nonneg _) hmass) ha)
 rw [← hA]
 have hκ : 0 < 1 + η + A := by linarith
 obtain ⟨c, hc⟩ : ∃ c : ℝ, c^2 = (1 + η + A)⁻¹ :=
  ⟨√((1 + η + A)⁻¹), Real.sq_sqrt (inv_nonneg.2 hκ.le)⟩
 obtain ⟨s, hs⟩ : ∃ s : E d → ℝ, ∀ ζ, s ζ^2
   = Vs(τ).real (⇑F ⁻¹' {ζ}) :=
  ⟨fun ζ => √(Vs(τ).real (⇑F ⁻¹' {ζ})),
   fun ζ => Real.sq_sqrt measureReal_nonneg⟩
 have hBes : IsBessel Ω (Sum.elim (fun l => (c : ℂ) • G l)
   (fun ζ : {ζ : E d // ζ ∈ F.range} => ((c*s ζ.1 : ℝ) : ℂ) • W Ψ ζ.1)) := by
  constructor
  ·rintro (l | ζ)
   ·simp only [Sum.elim_inl]
    exact Submodule.smul_mem _ _ (hG l)
   ·simp only [Sum.elim_inr]
    exact Submodule.smul_mem _ _ (t_wave_mem hΨ hΨc hΨs ζ.1)
  ·intro h hh
   rw [Fintype.sum_sum_type]
   simp only [Sum.elim_inl, Sum.elim_inr, t_ip_smul]
   have e1 : ∑ ζ : {ζ : E d // ζ ∈ F.range}, (c*s ζ.1)^2*‖ip (W Ψ ζ.1) h‖^2
     = c^2*∫ ξ in Se(τ), ‖ip (W Ψ (F ξ)) h‖^2 := by
    rw [(t_simple (μ := Vs(τ)) F
     (fun ζ => ‖ip (W Ψ ζ) h‖^2)).2, Finset.mul_sum,
     ← Finset.sum_coe_sort F.range]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [← hs]
    try beta_reduce
    ring
   rw [e1, ← Finset.mul_sum, ← mul_add, hc, inv_mul_le_iff₀ hκ]
   obtain ⟨_, q2, _⟩ := t_plancherel hΨ hΨc hh
   have hH : Integrable (fun x => ‖h x‖^2) := t_sqi hh
   have b1 := hdom h hh
   have b2 : ∫ x, (1 - Ψ x^2)*‖h x‖^2
     = (∫ x, ‖h x‖^2) - ∫ x, Ψ x^2*‖h x‖^2 := by
    have e : ∀ x, (1 - Ψ x^2)*‖h x‖^2 = ‖h x‖^2 - Ψ x^2*‖h x‖^2 :=
     fun x => by ring
    exact (t_ic e).trans (integral_sub hH q2)
   have b3 : 0 ≤ ∑ l, ‖ip (G l) h‖^2 := Finset.sum_nonneg fun l _ => sq_nonneg _
   have b4 := t_sea_le hΨ hΨc hR F hF hη hh
   have b5 : (1 + 1 / η)*(K2(R, Ψ, h)
    *∫ ξ in Se(τ), ‖F ξ - ξ‖^2) = A*∫ x, ‖h x‖^2 := by
    rw [hA]
    ring
   rw [b5] at b4
   rw [b2] at b1
   have b6 : η*(∫ x, Ψ x^2*‖h x‖^2) ≤ η*∫ x, ‖h x‖^2 :=
    t_ml (by linarith) hη.le
   linarith
 have key := IsBessel.le_rieszMean hd hΩ hne hvol hBes θ
 rw [Fintype.sum_sum_type] at key
 simp only [Sum.elim_inl, Sum.elim_inr] at key
 have k1 : ∑ l, (θ*mass ((c : ℂ) • G l) - energy ((c : ℂ) • G l))
   = c^2*∑ l, (θ*mass (G l) - energy (G l)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl : CD (G l) ∧ HC (G l) ∧ tsupport (G l) ⊆ Ω := hG l
  rw [t_mass_smul, t_energy_smul c (hl.1.differentiable (by simp))]
  ring
 have k2 : ∑ ζ : {ζ : E d // ζ ∈ F.range}, (θ*mass (((c*s ζ.1 : ℝ) : ℂ) • W Ψ ζ.1)
    - energy (((c*s ζ.1 : ℝ) : ℂ) • W Ψ ζ.1))
   = c^2*∫ ξ in Se(τ), (θ*mass Ψ - energy Ψ - kin (F ξ)*mass Ψ) := by
  rw [(t_simple (μ := Vs(τ)) F
   (fun ζ => θ*mass Ψ - energy Ψ - kin ζ*mass Ψ)).2, Finset.mul_sum,
   ← Finset.sum_coe_sort F.range]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [t_mass_smul, t_energy_smul _ ((t_wcd hΨ ζ.1).differentiable (by simp)),
   t_wave_mass, t_wave_energy hΨ hΨc, ← hs]
  try beta_reduce
  ring
 have ik : Integrable (fun ξ => kin (F ξ)*mass Ψ) Vs(τ) :=
  (t_simple (μ := Vs(τ)) F (fun ζ => kin ζ*mass Ψ)).1
 have k3 : ∫ ξ in Se(τ), (θ*mass Ψ - energy Ψ - kin (F ξ)*mass Ψ)
   = seaDensity d τ*(θ*mass Ψ - energy Ψ)
    - (∫ ξ in Se(τ), kin (F ξ))*mass Ψ := by
  calc ∫ ξ in Se(τ), (θ*mass Ψ - energy Ψ - kin (F ξ)*mass Ψ)
    = (∫ _ξ in Se(τ), (θ*mass Ψ - energy Ψ))
     - ∫ ξ in Se(τ), kin (F ξ)*mass Ψ :=
     integral_sub (integrable_const _) ik
   _ = _ := by
     rw [setIntegral_const, smul_eq_mul, integral_mul_const]
     rfl
 rw [k1, k2, k3, ← mul_add, hc, inv_mul_le_iff₀ hκ] at key
 exact key
private theorem t_le_of_eps {T r : ℝ} (h : ∀ η : ℝ, 0 < η → T ≤ (1 + η)*r) : T ≤ r := by
 refine le_of_forall_pos_le_add fun ε hε => ?_
 have h1 : 0 < |r| + 1 := by positivity
 have h2 := h (ε / (|r| + 1)) (div_pos hε h1)
 have h3 : ε / (|r| + 1)*(|r| + 1) = ε := div_mul_cancel₀ _ h1.ne'
 have h4 : ε / (|r| + 1)*r ≤ ε / (|r| + 1)*(|r| + 1) :=
  t_ml (by linarith [le_abs_self r]) (div_pos hε h1).le
 linarith

/-- The trial state `∑_l |G_l⟩⟨G_l| + Ψ 1(-Δ < τ) Ψ`. -/
theorem trial_le_rieszMean {Ω : Set (E d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
  (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι] {G : ι → E d → ℂ} (hG : ∀ l, G l ∈ testFunctions Ω)
  {Ψ : E d → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) (hΨs : tsupport Ψ ⊆ Ω)
  (hdom : ∀ h : E d → ℂ, MemLp h 2 → ∑ l, ‖ip (G l) h‖ ^ 2 ≤ ∫ x, (1 - Ψ x ^ 2) * ‖h x‖ ^ 2)
  (θ τ : ℝ) (hτ : 0 < τ) :
  ∑ l, (θ * mass (G l) - energy (G l))
   + (seaDensity d τ * (θ * mass Ψ - energy Ψ) - seaKinetic d τ * mass Ψ) ≤ rieszMean 1 Ω θ := by
 haveI := t_fin (d := d) τ
 obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ R := by
  have hK : IsCompact (tsupport Ψ) := hΨc
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E d)).1 hK.isBounded
  exact ⟨R, fun x hx => mem_closedBall_zero_iff.1 (hR (subset_tsupport Ψ hx))⟩
 have h0 : (0 : E d) ∈ Se(τ) := by
  have h1 : kin (0 : E d) = 0 := by simp [kin]
  have h2 : kin (0 : E d) < τ := by rw [h1]; exact hτ
  exact h2
 obtain ⟨F, hF, hlim⟩ : ∃ F : ℕ → SF, (∀ n ξ, kin (F n ξ) < τ) ∧
   ∀ ξ : E d, kin ξ < τ → Tendsto (fun n => F n ξ) atTop (𝓝 ξ) := by
  refine ⟨fun n => SimpleFunc.approxOn (fun ξ : E d => ξ) measurable_id
   Se(τ) 0 h0 n, fun n ξ => ?_, fun ξ hξ => ?_⟩
  ·exact SimpleFunc.approxOn_mem (f := fun ξ : E d => ξ) measurable_id h0 n ξ
  ·have hξ' : ξ ∈ Se(τ) := hξ
   exact SimpleFunc.tendsto_approxOn (f := fun ξ : E d => ξ) measurable_id h0
    (subset_closure hξ')
 have L1 : Tendsto (fun n => ∫ ξ in Se(τ), kin (F n ξ)) atTop
   (𝓝 (seaKinetic d τ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => τ) (fun n => ?_) (integrable_const τ)
   (fun n => ae_of_all _ fun ξ => ?_) ((ae_restrict_mem (t_meas τ)).mono fun ξ h => ?_)
  ·exact (t_simple (μ := Vs(τ)) (F n) (fun ζ => kin ζ)).1.aestronglyMeasurable
  ·rw [Real.norm_of_nonneg (t_kin_nonneg _)]
   exact (hF n ξ).le
  ·exact (t_kin_cont.tendsto ξ).comp (hlim ξ h)
 have L2 : Tendsto (fun n => ∫ ξ in Se(τ), ‖F n ξ - ξ‖^2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫ ξ in Se(τ), ‖F n ξ - ξ‖^2) atTop
    (𝓝 (∫ _ξ in Se(τ), (0 : ℝ))) := by
   refine tendsto_integral_of_dominated_convergence (fun _ => (2*(τ + 1))^2)
    (fun n => (t_dist_int (F n) (hF n)).1) (integrable_const _)
    (fun n => (t_dist_int (F n) (hF n)).2) ((ae_restrict_mem (t_meas τ)).mono fun ξ h => ?_)
   have h2 := (((hlim ξ h).sub_const ξ).norm).pow 2
   have h3 : ‖ξ - ξ‖^2 = 0 := by simp
   rw [h3] at h2
   exact h2
  rwa [integral_zero] at h1
 refine t_le_of_eps fun η hη => ?_
 have hl := ((L1.mul_const (mass Ψ)).const_sub
  (seaDensity d τ*(θ*mass Ψ - energy Ψ))).const_add (∑ l, (θ*mass (G l) - energy (G l)))
 have hr := (((L2.const_mul ((tp*R)^2*mass Ψ)).const_mul (1 + 1 / η)).const_add
  (1 + η)).mul_const (rieszMean 1 Ω θ)
 have hfin := le_of_tendsto_of_tendsto' hl hr fun n =>
  t_core hd hΩ hne hvol hG hΨ hΨc hΨs hdom θ hR (F n) (hF n) hη
 rw [mul_zero, mul_zero, add_zero] at hfin
 exact hfin

end OptimalBalls

end
