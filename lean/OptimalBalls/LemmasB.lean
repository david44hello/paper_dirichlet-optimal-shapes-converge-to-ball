-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Paper

/-! # Lemmas 3.3, 3.4 and 5.1 of the paper -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- **Lemma 3.3** of the paper: `s_{γ,d} ≥ L_{γ,d-1}/4` for `d ≥ 2` and `γ ≥ 3/2`. Assumed: the inequality of Laptev and
Weidl in dimension `d - 1`. -/
theorem lemma_3_3 [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 3 / 2 ≤ γ) (hLW : LaptevWeidl γ (d - 1)) :
    1 / 4 * weylConst γ (d - 1) ≤ surfaceConst γ d :=
  surfaceConst_ge hd hγ hLW

/-! ### The volume of cubes and layers -/

private lemma pl_pow_sub_le (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    t ^ (n + 1) - s ^ (n + 1) ≤ ((n : ℝ) + 1) * t ^ n * (t - s) := by
  have ht : 0 ≤ t := hs.trans hst
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : s ^ (n + 1) * (t - s) ≤ t ^ (n + 1) * (t - s) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst _) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left ih ht
    push_cast
    calc t ^ (n + 1 + 1) - s ^ (n + 1 + 1) = t * (t ^ (n + 1) - s ^ (n + 1)) + s ^ (n + 1) * (t - s) := by ring
      _ ≤ t * (((n : ℝ) + 1) * t ^ n * (t - s)) + t ^ (n + 1) * (t - s) := add_le_add h2 h1
      _ = ((n : ℝ) + 1 + 1) * t ^ (n + 1) * (t - s) := by ring

private lemma pl_cube_preimage (r : ℝ) :
    cube d r = (WithLp.ofLp : E d → Fin d → ℝ) ⁻¹' (Set.pi univ fun _ : Fin d => Ioo (-r) r) := by
  ext x
  exact ⟨fun h i _ => abs_lt.1 (h i), fun h i => abs_lt.2 (h i (mem_univ i))⟩

private lemma pl_measurableSet_cube (r : ℝ) : MeasurableSet (cube d r) := by
  rw [pl_cube_preimage]
  exact (PiLp.volume_preserving_ofLp (Fin d)).measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)

private lemma pl_volume_cube {r : ℝ} (hr : 0 ≤ r) : volume (cube d r) = ENNReal.ofReal ((2 * r) ^ d) := by
  have h : volume (cube d r) = volume (Set.pi univ fun _ : Fin d => Ioo (-r) r) := by
    rw [pl_cube_preimage]
    exact (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet
  have h2 : r - -r = 2 * r := by ring
  rw [h, Real.volume_pi_Ioo]
  simp only [h2]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (show 0 ≤ 2 * r by linarith)]

private lemma pl_volume_cube_ne_top {r : ℝ} (hr : 0 ≤ r) : volume (cube d r) ≠ ⊤ := by
  rw [pl_volume_cube hr]
  exact ENNReal.ofReal_ne_top

private lemma pl_volumeReal_cube {r : ℝ} (hr : 0 ≤ r) : volume.real (cube d r) = (2 * r) ^ d := by
  rw [measureReal_def, pl_volume_cube hr, ENNReal.toReal_ofReal (pow_nonneg (show 0 ≤ 2 * r by linarith) d)]

private lemma pl_cube_mono {r r' : ℝ} (h : r ≤ r') : cube d r ⊆ cube d r' :=
  fun _ hx i => (hx i).trans_le h

/-- The volume of the layer of width `2w` inside of the cube. -/
theorem layer_volume (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ S w : ℝ, 0 < w → 2 * w ≤ S →
    volume.real (cube d S \ cube d (S - 2 * w)) ≤ C * w * S ^ (d - 1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨4 * d * 2 ^ (d - 1), mul_pos (mul_pos four_pos hd0) (pow_pos two_pos _), fun S w hw hS => ?_⟩
  have hS0 : 0 ≤ S := by linarith
  have hS1 : 0 ≤ S - 2 * w := by linarith
  have hsub : cube d (S - 2 * w) ⊆ cube d S := pl_cube_mono (by linarith)
  rw [measureReal_sdiff hsub (pl_measurableSet_cube _) (pl_volume_cube_ne_top hS0),
    pl_volumeReal_cube hS0, pl_volumeReal_cube hS1]
  have h := pl_pow_sub_le (d - 1) (s := 2 * (S - 2 * w)) (t := 2 * S) (by linarith) (by linarith)
  have e : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  rw [Nat.sub_add_cancel hd, e] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_pow]
  ring

/-! ### The cut-off function and the cube -/

/-- `cut_grad` in the form that is used below. -/
private lemma pl_cut_grad [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ S w : ℝ, 1 ≤ w → 8 * w ≤ S → ∀ x : E d,
    gradSq (fun y : E d => cut S w y) x ≤ C / w ^ 2 ∧
    (x ∈ cube d (S - 2 * w) → gradSq (fun y : E d => cut S w y) x = 0) ∧
    (x ∉ cube d S → gradSq (fun y : E d => cut S w y) x = 0) := by
  obtain ⟨C, hC, h⟩ := cut_grad d
  refine ⟨C, hC, fun S w hw _ x => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h S w (by linarith) x
  exact ⟨h1, h2, fun hx => h3 fun hx' => hx (pl_cube_mono (by linarith) hx')⟩

/-- `cube_std` in the form that is used below. -/
private lemma pl_cube_std [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E d), IsOpen Ω →
    volume Ω ≠ ⊤ → ∀ (N : ℕ) (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ), IsBessel Ω v →
    (∀ k, MeasurableSet (occ k)) → ∀ S w : ℝ, 1 ≤ w → 8 * w ≤ S →
    Integrable (fun θ => localEnergy θ Ω (occFam v occ θ) (fun x => cut S w x ^ 2)
      + ∫ x, gradSq (fun y : E d => cut S w y) x * dens (occFam v occ θ) x) (rieszMeasure γ) ∧
    surfaceConst γ d * (2 * S) ^ (d - 1) ≤
      (∫ θ, (localEnergy θ Ω (occFam v occ θ) (fun x => cut S w x ^ 2)
        + ∫ x, gradSq (fun y : E d => cut S w y) x * dens (occFam v occ θ) x) ∂(rieszMeasure γ))
      + C * (S ^ (d - 1) / w)
      + C * volume.real ((cube d S \ cube d (S - 3 * w)) ∩ symmDiff Ω (halfSpace d)) + C * (w * S ^ (d - 2)) := by
  obtain ⟨C, hC, h⟩ := cube_std (d := d) hd hγ
  refine ⟨C, hC, fun Ω hΩ hv N v occ hB hocc S w hw hS => ?_⟩
  obtain ⟨h1, h2⟩ := h Ω hΩ hv N v occ hB hocc S w hw hS
  exact ⟨h1, h2.trans (le_of_eq (by ring))⟩

/-- The density of the occupied states as a sum of indicators. -/
private lemma pl_dens [NeZero d] {N : ℕ} (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ) (θ : ℝ) (x : E d) :
    dens (occFam v occ θ) x = ∑ k, (occ k).indicator (fun _ => ‖v k x‖ ^ 2) θ := by
  unfold dens occFam
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : θ ∈ occ k
  · simp [h]
  · simp [h]

/-! ### The gradient term -/

private lemma pl_gradSq_nonneg (f : E d → ℝ) (x : E d) : 0 ≤ gradSq f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma pl_measurable_gradSq (f : E d → ℝ) : Measurable fun x => gradSq f x := by
  change Measurable fun x => ∑ i : Fin d, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2
  exact Finset.measurable_fun_sum _ fun i _ => (measurable_fderiv_apply_const ℝ f _).norm.pow_const 2

private lemma pl_dens_nonneg [NeZero d] {N : ℕ} (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ) (θ : ℝ) (x : E d) :
    0 ≤ dens (occFam v occ θ) x := by
  rw [pl_dens]
  exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => sq_nonneg _) _

private lemma pl_integrable_sq {Ω : Set (E d)} {u : E d → ℂ} (hu : u ∈ testFunctions Ω) :
    Integrable fun x => ‖u x‖ ^ 2 := by
  have hu' : ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω := hu
  refine (hu'.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hu'.2.1.isCompact fun x hx => ?_)
  change ‖u x‖ ^ 2 = 0
  rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_pow two_ne_zero]

private lemma pl_inner [NeZero d] {Ω : Set (E d)} {N : ℕ} {v : Fin N → E d → ℂ} (hB : IsBessel Ω v)
    (occ : Fin N → Set ℝ) {f : E d → ℝ} {K : ℝ} (hK : ∀ x, gradSq f x ≤ K) (θ : ℝ) :
    ∫ x, gradSq f x * dens (occFam v occ θ) x
      = ∑ k, (occ k).indicator (fun _ => ∫ x, gradSq f x * ‖v k x‖ ^ 2) θ := by
  have hi : ∀ k, Integrable fun x => gradSq f x * ‖v k x‖ ^ 2 := fun k =>
    (pl_integrable_sq (hB.mem k)).bdd_mul (c := K) (pl_measurable_gradSq f).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pl_gradSq_nonneg f x)]
        exact hK x)
  have e : ∀ x, gradSq f x * dens (occFam v occ θ) x
      = ∑ k, (occ k).indicator (fun _ => gradSq f x * ‖v k x‖ ^ 2) θ := by
    intro x
    rw [pl_dens, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : θ ∈ occ k
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, mul_zero]
  simp only [e]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : θ ∈ occ k
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, integral_zero]
  · intro k _
    by_cases h : θ ∈ occ k
    · simp only [indicator_of_mem h]
      exact hi k
    · simp only [indicator_of_notMem h]
      exact integrable_zero _ _ _

private lemma pl_integrable_grad [NeZero d] {γ : ℝ} (hγ : 1 ≤ γ) {Ω : Set (E d)} {N : ℕ} {v : Fin N → E d → ℂ}
    (hB : IsBessel Ω v) {occ : Fin N → Set ℝ} (hocc : ∀ k, MeasurableSet (occ k)) {f : E d → ℝ} {K : ℝ}
    (hK : ∀ x, gradSq f x ≤ K) :
    Integrable (fun θ => ∫ x, gradSq f x * dens (occFam v occ θ) x) (rieszMeasure γ) := by
  haveI := isFiniteMeasure_rieszMeasure hγ
  simp only [pl_inner hB occ hK]
  exact integrable_finsetSum _ fun k _ => (integrable_const _).indicator (hocc k)

private lemma pl_layer_bound {f g : E d → ℝ} {A : Set (E d)} (hA : MeasurableSet A) (hAv : volume A ≠ ⊤) {K D : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x, f x ≤ K) (hfA : ∀ x, x ∉ A → f x = 0) (hg0 : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ D) :
    ∫ x, f x * g x ≤ volume.real A * (K * D) := by
  have hi : Integrable (A.indicator fun _ : E d => K * D) :=
    (integrable_indicator_iff hA).2 (integrableOn_const hAv)
  have h : ∫ x, f x * g x ≤ ∫ x, A.indicator (fun _ : E d => K * D) x := by
    refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (hf0 x) (hg0 x)) hi (ae_of_all _ fun x => ?_)
    change f x * g x ≤ A.indicator (fun _ : E d => K * D) x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact mul_le_mul (hf x) (hg x) (hg0 x) ((hf0 x).trans (hf x))
    · rw [indicator_of_notMem hx, hfA x hx, zero_mul]
  rwa [integral_indicator_const _ hA, smul_eq_mul] at h

private lemma pl_const {C₂ C₃ D w q V : ℝ} (hw : 0 < w) (hC₂ : 0 < C₂) (hD : 0 ≤ D) (hV : V ≤ C₃ * w * q) :
    V * (C₂ / w ^ 2 * D) ≤ C₂ * C₃ * (D * (q / w)) := by
  have h : 0 ≤ C₂ / w ^ 2 * D := mul_nonneg (div_nonneg hC₂.le (sq_nonneg w)) hD
  refine (mul_le_mul_of_nonneg_right hV h).trans (le_of_eq ?_)
  field_simp

private lemma pl_final {s X Y q V W D C₁ a : ℝ} (hC₁ : 0 ≤ C₁) (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q) (hV : 0 ≤ V)
    (hW : 0 ≤ W) (h : s ≤ X + Y + C₁ * q + C₁ * V + C₁ * W) (hY : Y ≤ a * (D * q)) :
    s ≤ X + (C₁ + a) * (1 + D) * q + (C₁ + a) * V + (C₁ + a) * W := by
  have h1 := mul_nonneg hC₁ (mul_nonneg hD hq)
  have h2 := mul_nonneg ha hq
  have h3 := mul_nonneg ha hV
  have h4 := mul_nonneg ha hW
  have e : X + (C₁ + a) * (1 + D) * q + (C₁ + a) * V + (C₁ + a) * W
      = (X + a * (D * q) + C₁ * q + C₁ * V + C₁ * W) + (C₁ * (D * q) + a * q + a * V + a * W) := by ring
  rw [e]
  linarith

/-- **Lemma 3.4** of the paper, for states of finite rank. Let `d ≥ 2`, `γ ≥ 1`, `Ω` open of finite measure, `v` a finite
Bessel family of test functions in `Ω`, the `k`-th one occupied at the energies in the measurable set `occ k`, and let the
density of the occupied states be at most `D` at every point and energy. For `8w ≤ S`, `w ≥ 1` and the cut-off
`φ = cut S w` in the cube `(-S,S)^d` the localized energy is at least `s_{γ,d} (2S)^{d-1}` up to three error terms. In
the second one the layer has the width `3w`, in the paper `2w`. The constant depends on `d` and `γ` only. -/
theorem lemma_3_4 [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E d), IsOpen Ω →
    volume Ω ≠ ⊤ → ∀ (N : ℕ) (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ), IsBessel Ω v →
    (∀ k, MeasurableSet (occ k)) → ∀ D : ℝ, (∀ θ ∈ Ioc (0 : ℝ) 1, ∀ x, dens (occFam v occ θ) x ≤ D) →
    ∀ S w : ℝ, 1 ≤ w → 8 * w ≤ S →
    surfaceConst γ d * (2 * S) ^ (d - 1) ≤
      (∫ θ, localEnergy θ Ω (occFam v occ θ) (fun x => cut S w x ^ 2) ∂(rieszMeasure γ))
      + C * (1 + D) * (S ^ (d - 1) / w)
      + C * volume.real ((cube d S \ cube d (S - 3 * w)) ∩ symmDiff Ω (halfSpace d)) + C * (w * S ^ (d - 2)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := pl_cube_std (d := d) hd hγ
  obtain ⟨C₂, hC₂, H₂⟩ := pl_cut_grad (d := d)
  obtain ⟨C₃, hC₃, H₃⟩ := layer_volume (d := d) (by omega)
  have hγ0 : 0 ≤ γ := by linarith
  have ha : 0 ≤ γ * (C₂ * C₃) := mul_nonneg hγ0 (mul_pos hC₂ hC₃).le
  refine ⟨C₁ + γ * (C₂ * C₃), by linarith, fun Ω hΩ hvol N v occ hB hocc D hD S w hw hS => ?_⟩
  haveI := isFiniteMeasure_rieszMeasure hγ
  have hw0 : 0 < w := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hD0 : 0 ≤ D := (pl_dens_nonneg v occ 1 0).trans (hD 1 ⟨zero_lt_one, le_rfl⟩ 0)
  obtain ⟨hint, hmain⟩ := H₁ Ω hΩ hvol N v occ hB hocc S w hw hS
  have hG := pl_integrable_grad hγ hB hocc (f := fun y : E d => cut S w y) fun x => (H₂ S w hw hS x).1
  have hL : Integrable (fun θ => localEnergy θ Ω (occFam v occ θ) (fun x => cut S w x ^ 2)) (rieszMeasure γ) := by
    refine (hint.sub hG).congr (ae_of_all _ fun θ => ?_)
    first
      | (simp only [Pi.sub_apply, add_sub_cancel_right]
         done)
      | exact add_sub_cancel_right _ _
  rw [integral_add hL hG] at hmain
  have hA : MeasurableSet (cube d S \ cube d (S - 2 * w)) :=
    (pl_measurableSet_cube _).diff (pl_measurableSet_cube _)
  have hAv : volume (cube d S \ cube d (S - 2 * w)) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hx => hx.1) (pl_volume_cube_ne_top hS0)
  have hin : ∀ θ ∈ Ioc (0 : ℝ) 1, ∫ x, gradSq (fun y : E d => cut S w y) x * dens (occFam v occ θ) x
      ≤ C₂ * C₃ * (D * (S ^ (d - 1) / w)) := by
    intro θ hθ
    refine (pl_layer_bound hA hAv (fun x => pl_gradSq_nonneg _ x) (fun x => (H₂ S w hw hS x).1) (fun x hx => ?_)
      (fun x => pl_dens_nonneg v occ θ x) (hD θ hθ)).trans
      (pl_const hw0 hC₂ hD0 (H₃ S w hw0 (by linarith)))
    by_cases h : x ∈ cube d S
    · refine (H₂ S w hw hS x).2.1 ?_
      by_contra h'
      exact hx ⟨h, h'⟩
    · exact (H₂ S w hw hS x).2.2 h
  have hY : ∫ θ, (∫ x, gradSq (fun y : E d => cut S w y) x * dens (occFam v occ θ) x) ∂(rieszMeasure γ)
      ≤ γ * (C₂ * C₃) * (D * (S ^ (d - 1) / w)) := by
    have h := integral_mono_ae hG (integrable_const (C₂ * C₃ * (D * (S ^ (d - 1) / w))))
      ((rieszMeasure_ae γ).mono fun θ hθ => hin θ hθ)
    rw [integral_const, measureReal_def, rieszMeasure_univ hγ, ENNReal.toReal_ofReal hγ0, smul_eq_mul] at h
    exact h.trans (le_of_eq (by ring))
  exact pl_final hC₁.le ha hD0 (div_nonneg (pow_nonneg hS0 _) hw0.le) measureReal_nonneg
    (mul_nonneg hw0.le (pow_nonneg hS0 _)) hmain hY

/-- **Lemma 5.1** of the paper: for `d ≥ 2`, `γ ≥ 1`, `R_n → ∞` and open sets `E_n` of volume one with
`limsup R_n^{1-d} 𝒳_γ(R_n E_n) ≤ s_{γ,d} Per(B)` the sets converge to the ball `B` in measure and up to translations, and
`R_n^{1-d} 𝒳_γ(R_n E_n) → s_{γ,d} Per(B)`. Assumed: De Giorgi's structure theorem and the isoperimetric inequality with
its case of equality. -/
theorem lemma_5_1 [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d)
    (hiso : IsoperimetricInequality d) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hRpos : ∀ n, 0 < R n)
    {En : ℕ → Set (E d)} (hopen : ∀ n, IsOpen (En n)) (hvol : ∀ n, volume (En n) = 1)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, excess γ (dilate (R n) (En n)) / R n ^ (d - 1)
      ≤ surfaceConst γ d * (perimeter (unitBall d)).toReal + ε) :
    Tendsto (fun n => ⨅ y : E d, volume (symmDiff (En n) (translate (unitBall d) y))) atTop (𝓝 0) ∧
    Tendsto (fun n => excess γ (dilate (R n) (En n)) / R n ^ (d - 1)) atTop
      (𝓝 (surfaceConst γ d * (perimeter (unitBall d)).toReal)) :=
  compactness hd hγ hDG hiso hR hRpos hopen hvol fun ε hε => (hlim ε hε).mono fun n hn =>
    (div_le_iff₀ (pow_pos (hRpos n) _)).mp hn

end OptimalBalls

end
