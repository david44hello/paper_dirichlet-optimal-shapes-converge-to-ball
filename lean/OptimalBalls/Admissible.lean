-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Remainder

/-! # Lemma 2.1 of the paper for all admissible operators -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- The function `u` with the weak gradient `g` belongs to `H¹_0(Ω; ℂ)`: it is the limit of test functions in `Ω` in
the norm of `H¹`. -/
def InH10 (Ω : Set (E d)) (u : E d → ℂ) (g : Fin d → E d → ℂ) : Prop :=
  MemLp u 2 ∧ (∀ i, MemLp (g i) 2) ∧ ∃ w : ℕ → E d → ℂ, (∀ n, w n ∈ testFunctions Ω) ∧
    Tendsto (fun n => ∫ x, ‖w n x - u x‖ ^ 2) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun n => ∫ x, ‖pd i (w n) x - g i x‖ ^ 2) atTop (𝓝 0)

/-- An admissible operator `Γ = ∑_l ν_l |G_l⟩⟨G_l|` for `Ω`, `0 ≤ Γ ≤ 1_Ω`: orthonormal functions `G_l` in `H¹_0(Ω)`
with `0 ≤ ν_l ≤ 1` and `∑_l ν_l (1 + ‖∇G_l‖²) < ∞`. -/
structure AdmissibleOp (Ω : Set (E d)) where
  /-- the occupation numbers -/
  ν : ℕ → ℝ
  nonneg : ∀ l, 0 ≤ ν l
  le_one : ∀ l, ν l ≤ 1
  /-- the orthonormal functions -/
  G : ℕ → E d → ℂ
  /-- their gradients -/
  g : ℕ → Fin d → E d → ℂ
  mem : ∀ l, InH10 Ω (G l) (g l)
  orth : ∀ k l, ip (G k) (G l) = Set.indicator {k} (fun _ => 1) l
  summable : Summable fun l => ν l * (1 + ∑ i, ∫ x, ‖g l i x‖ ^ 2)

/-- `𝒳_θ(Γ,Ω) = ∫ (t - θρ + L_θ 1_Ω)` for an admissible operator. -/
def AdmissibleOp.excess {Ω : Set (E d)} (Γ : AdmissibleOp Ω) (θ : ℝ) : ℝ :=
  ∑' l, Γ.ν l * ((∑ i, ∫ x, ‖Γ.g l i x‖ ^ 2) - θ) + seaEnergy d θ * volume.real Ω

/-! ### Auxiliary lemmas -/

private lemma tf_iff {Ω : Set (E d)} {u : E d → ℂ} (hu : u ∈ testFunctions Ω) :
    ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω := hu

private lemma tf_ml {Ω : Set (E d)} {u : E d → ℂ} (hu : u ∈ testFunctions Ω) : MemLp u 2 :=
  (tf_iff hu).1.continuous.memLp_of_hasCompactSupport (tf_iff hu).2.1

private lemma pd_ml {Ω : Set (E d)} {u : E d → ℂ} (hu : u ∈ testFunctions Ω) (i : Fin d) :
    MemLp (pd i u) 2 := by
  have h := tf_iff hu
  have hc : Continuous (fun x => fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))) :=
    (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (fun x => fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))) :=
    h.2.1.fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))
  exact hc.memLp_of_hasCompactSupport hs

private lemma inner_ip {u h : E d → ℂ} (hu : MemLp u 2) (hh : MemLp h 2) :
    inner ℂ (hu.toLp u) (hh.toLp h) = ip u h := by
  rw [L2.inner_def]
  unfold ip
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hh.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply]
  exact mul_comm _ _

private lemma ip_self_eq (f : E d → ℂ) : ip f f = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  unfold ip
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (starRingEnd ℂ) (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.conj_mul']
  exact (Complex.ofReal_pow _ _).symm

private lemma nsq {f : E d → ℂ} (hf : MemLp f 2) : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (hf.toLp f)
  rw [inner_ip, ip_self_eq] at h2
  rw [← h2]
  first
    | exact Complex.ofReal_re _
    | simp

private lemma tl {f : ℕ → E d → ℂ} {a : E d → ℂ} (hf : ∀ n, MemLp (f n) 2) (ha : MemLp a 2)
    (h : Tendsto (fun n => ∫ x, ‖f n x - a x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(hf n).toLp (f n) - ha.toLp a‖) atTop (𝓝 0) := by
  have h1 : ∀ n, √(∫ x, ‖f n x - a x‖ ^ 2) = ‖(hf n).toLp (f n) - ha.toLp a‖ := by
    intro n
    have e : ∫ x, ‖f n x - a x‖ ^ 2 = ‖((hf n).sub ha).toLp (f n - a)‖ ^ 2 :=
      (nsq ((hf n).sub ha)).symm
    rw [e, Real.sqrt_sq (norm_nonneg _), MemLp.toLp_sub]
  have h2 := h.sqrt
  rw [Real.sqrt_zero] at h2
  exact h2.congr h1

private lemma massT {f : ℕ → E d → ℂ} {a : E d → ℂ} (hf : ∀ n, MemLp (f n) 2) (ha : MemLp a 2)
    (h : Tendsto (fun n => ∫ x, ‖f n x - a x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => mass (f n)) atTop (𝓝 (∫ x, ‖a x‖ ^ 2)) := by
  have h1 : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (ha.toLp a)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (tl hf ha h)
  have h2 := h1.norm.pow 2
  rw [nsq ha] at h2
  exact h2.congr fun n => nsq (hf n)

private lemma energy_sum' {Ω : Set (E d)} {u : E d → ℂ} (hu : u ∈ testFunctions Ω) :
    energy u = ∑ i, mass (pd i u) := by
  change ∫ x, ∑ i, ‖pd i u x‖ ^ 2 = ∑ i, ∫ x, ‖pd i u x‖ ^ 2
  exact integral_finsetSum _ fun i _ =>
    (memLp_two_iff_integrable_sq_norm (pd_ml hu i).aestronglyMeasurable).1 (pd_ml hu i)

private lemma mass_smul' (c : ℝ) (u : E d → ℂ) : mass ((c : ℂ) • u) = c ^ 2 * mass u := by
  unfold mass
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change ‖(c : ℂ) • u x‖ ^ 2 = c ^ 2 * ‖u x‖ ^ 2
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma energy_smul' {Ω : Set (E d)} {u : E d → ℂ} (hu : u ∈ testFunctions Ω) (c : ℝ) :
    energy ((c : ℂ) • u) = c ^ 2 * energy u := by
  have hm : (c : ℂ) • u ∈ testFunctions Ω := (testFunctions Ω).smul_mem (c : ℂ) hu
  rw [energy_sum' hm, energy_sum' hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pd i ((c : ℂ) • u) = (c : ℂ) • pd i u := by
    funext x
    have hd : DifferentiableAt ℝ u x := (tf_iff hu).1.differentiable (by simp) x
    exact congrArg (fun L : E d →L[ℝ] ℂ => L (EuclideanSpace.single i (1 : ℝ)))
      (hd.hasFDerivAt.const_smul (c : ℂ)).fderiv
  rw [h, mass_smul']

private lemma ip_smul_left' (c : ℝ) (u h : E d → ℂ) : ip ((c : ℂ) • u) h = (c : ℂ) * ip u h := by
  unfold ip
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (starRingEnd ℂ) ((c : ℂ) * u x) * h x = (c : ℂ) * ((starRingEnd ℂ) (u x) * h x)
  rw [map_mul, Complex.conj_ofReal, mul_assoc]

private lemma bes_alg {ν a b δ H : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hab : a ≤ b + δ * H) (hbH : b ≤ H) :
    ν * a ^ 2 ≤ b ^ 2 + (2 * δ + δ ^ 2) * H ^ 2 := by
  have e1 : ν * a ^ 2 ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg a)
  have e2 : a ^ 2 ≤ (b + δ * H) ^ 2 := pow_le_pow_left₀ ha hab 2
  have e3 : b * (δ * H) ≤ H * (δ * H) := mul_le_mul_of_nonneg_right hbH (mul_nonneg hδ hH)
  nlinarith

private lemma bes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : ℕ → H}
    (he : Orthonormal ℂ e) {ν : ℕ → ℝ} (h0 : ∀ l, 0 ≤ ν l) (h1 : ∀ l, ν l ≤ 1) (N : ℕ)
    (w : Fin N → H) (h : H) :
    ∑ l : Fin N, ν l * ‖inner ℂ (w l) h‖ ^ 2
      ≤ (1 + ∑ l : Fin N, (2 * ‖w l - e l‖ + ‖w l - e l‖ ^ 2)) * ‖h‖ ^ 2 := by
  have hB : ∑ l : Fin N, ‖inner ℂ (e l) h‖ ^ 2 ≤ ‖h‖ ^ 2 :=
    (he.comp (fun l : Fin N => (l : ℕ)) Fin.val_injective).sum_inner_products_le h
      (s := Finset.univ)
  have hT : ∀ l : Fin N, ν l * ‖inner ℂ (w l) h‖ ^ 2
      ≤ ‖inner ℂ (e l) h‖ ^ 2 + (2 * ‖w l - e l‖ + ‖w l - e l‖ ^ 2) * ‖h‖ ^ 2 := by
    intro l
    refine bes_alg (h0 l) (h1 l) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) ?_ ?_
    · have e1 : inner ℂ (w l) h = inner ℂ (e l) h + inner ℂ (w l - e l) h := by
        rw [inner_sub_left]
        ring
      rw [e1]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_inner_le_norm _ _))
    · have e2 := norm_inner_le_norm (𝕜 := ℂ) (e l) h
      rwa [he.1 l, one_mul] at e2
  calc ∑ l : Fin N, ν l * ‖inner ℂ (w l) h‖ ^ 2
      ≤ ∑ l : Fin N, (‖inner ℂ (e l) h‖ ^ 2
          + (2 * ‖w l - e l‖ + ‖w l - e l‖ ^ 2) * ‖h‖ ^ 2) := Finset.sum_le_sum fun l _ => hT l
    _ = ∑ l : Fin N, ‖inner ℂ (e l) h‖ ^ 2
          + (∑ l : Fin N, (2 * ‖w l - e l‖ + ‖w l - e l‖ ^ 2)) * ‖h‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (1 + ∑ l : Fin N, (2 * ‖w l - e l‖ + ‖w l - e l‖ ^ 2)) * ‖h‖ ^ 2 := by
        rw [add_mul, one_mul]
        exact add_le_add hB le_rfl

/-- The scaled finite family is a Bessel family. -/
private lemma scaled_bessel {Ω : Set (E d)} {N : ℕ} {ν : ℕ → ℝ} (h0 : ∀ l, 0 ≤ ν l)
    {κ : ℝ} (hκ : 0 < κ) {w : Fin N → E d → ℂ} (hw : ∀ l, w l ∈ testFunctions Ω)
    (hb : ∀ h : E d → ℂ, MemLp h 2 →
      ∑ l : Fin N, ν l * ‖ip (w l) h‖ ^ 2 ≤ κ * ∫ x, ‖h x‖ ^ 2) :
    IsBessel Ω (fun l : Fin N => ((√(ν l / κ) : ℝ) : ℂ) • w l) := by
  refine ⟨fun l => (testFunctions Ω).smul_mem _ (hw l), fun h hh => ?_⟩
  have e : ∀ l : Fin N, ‖ip (((√(ν l / κ) : ℝ) : ℂ) • w l) h‖ ^ 2
      = κ⁻¹ * (ν l * ‖ip (w l) h‖ ^ 2) := by
    intro l
    rw [ip_smul_left', norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg (h0 l) hκ.le), div_eq_mul_inv]
    ring
  calc ∑ l : Fin N, ‖ip (((√(ν l / κ) : ℝ) : ℂ) • w l) h‖ ^ 2
      = κ⁻¹ * ∑ l : Fin N, ν l * ‖ip (w l) h‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => e l
    _ ≤ κ⁻¹ * (κ * ∫ x, ‖h x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hb h hh) (inv_nonneg.2 hκ.le)
    _ = ∫ x, ‖h x‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]

private lemma scaled_sum {Ω : Set (E d)} {N : ℕ} {ν : ℕ → ℝ} (h0 : ∀ l, 0 ≤ ν l)
    {κ : ℝ} (hκ : 0 < κ) {w : Fin N → E d → ℂ} (hw : ∀ l, w l ∈ testFunctions Ω) (θ : ℝ) :
    ∑ l : Fin N, (θ * mass (((√(ν l / κ) : ℝ) : ℂ) • w l)
        - energy (((√(ν l / κ) : ℝ) : ℂ) • w l))
      = κ⁻¹ * ∑ l : Fin N, ν l * (θ * mass (w l) - energy (w l)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mass_smul', energy_smul' (hw l), Real.sq_sqrt (div_nonneg (h0 l) hκ.le), div_eq_mul_inv]
  ring

/-- The bound for the first `N` states. -/
private lemma fin_bound {Ω : Set (E d)} {c θ : ℝ}
    (H : ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G →
      c * vExc Ω ≤ seaEnergy d θ * volume.real Ω - ∑ l, (θ * mass (G l) - energy (G l)))
    (Γ : AdmissibleOp Ω) (N : ℕ) :
    c * vExc Ω ≤ seaEnergy d θ * volume.real Ω
      - ∑ l : Fin N, Γ.ν l * (θ - ∑ i, ∫ x, ‖Γ.g l i x‖ ^ 2) := by
  have hG : ∀ l, MemLp (Γ.G l) 2 := fun l => (Γ.mem l).1
  have hg : ∀ l i, MemLp (Γ.g l i) 2 := fun l => (Γ.mem l).2.1
  have hex : ∀ l, ∃ w : ℕ → E d → ℂ, (∀ n, w n ∈ testFunctions Ω) ∧
      Tendsto (fun n => ∫ x, ‖w n x - Γ.G l x‖ ^ 2) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => ∫ x, ‖pd i (w n) x - Γ.g l i x‖ ^ 2) atTop (𝓝 0) :=
    fun l => (Γ.mem l).2.2
  choose w hw hw0 hw1 using hex
  have he : Orthonormal ℂ (fun l => (hG l).toLp (Γ.G l)) := by
    refine orthonormal_iff_ite.2 fun k l => ?_
    change inner ℂ ((hG k).toLp (Γ.G k)) ((hG l).toLp (Γ.G l)) = _
    rw [inner_ip, Γ.orth]
    rcases eq_or_ne k l with rfl | hk
    · simp
    · simp [hk, hk.symm]
  have hm : ∀ l, ∫ x, ‖Γ.G l x‖ ^ 2 = 1 := by
    intro l
    have h1 : ‖(hG l).toLp (Γ.G l)‖ = 1 := he.1 l
    rw [← nsq (hG l), h1, one_pow]
  have hwm : ∀ l n, MemLp (w l n) 2 := fun l n => tf_ml (hw l n)
  have hd : ∀ l, Tendsto (fun n => ‖(hwm l n).toLp (w l n) - (hG l).toLp (Γ.G l)‖) atTop (𝓝 0) :=
    fun l => tl (hwm l) (hG l) (hw0 l)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℝ, ∀ n, κ n = 1 + ∑ l : Fin N,
      (2 * ‖(hwm l n).toLp (w l n) - (hG l).toLp (Γ.G l)‖
        + ‖(hwm l n).toLp (w l n) - (hG l).toLp (Γ.G l)‖ ^ 2) := ⟨_, fun _ => rfl⟩
  have hκ1 : Tendsto κ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => 1 + ∑ l : Fin N,
        (2 * ‖(hwm l n).toLp (w l n) - (hG l).toLp (Γ.G l)‖
          + ‖(hwm l n).toLp (w l n) - (hG l).toLp (Γ.G l)‖ ^ 2)) atTop
        (𝓝 (1 + ∑ _l : Fin N, (2 * (0 : ℝ) + 0 ^ 2))) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun l _ =>
        ((hd l).const_mul 2).add ((hd l).pow 2))
    have h2 : (1 : ℝ) + ∑ _l : Fin N, (2 * (0 : ℝ) + 0 ^ 2) = 1 := by simp
    rw [h2] at h1
    exact h1.congr fun n => (hκ n).symm
  have hκ0 : ∀ n, 0 < κ n := by
    intro n
    rw [hκ n]
    have h1 : 0 ≤ ∑ l : Fin N, (2 * ‖(hwm l n).toLp (w l n) - (hG l).toLp (Γ.G l)‖
        + ‖(hwm l n).toLp (w l n) - (hG l).toLp (Γ.G l)‖ ^ 2) :=
      Finset.sum_nonneg fun l _ => by positivity
    linarith
  have hstep : ∀ n, c * vExc Ω ≤ seaEnergy d θ * volume.real Ω
      - (κ n)⁻¹ * ∑ l : Fin N, Γ.ν l * (θ * mass (w l n) - energy (w l n)) := by
    intro n
    have hB : IsBessel Ω (fun l : Fin N => ((√(Γ.ν l / κ n) : ℝ) : ℂ) • w l n) := by
      refine scaled_bessel (w := fun l : Fin N => w l n) Γ.nonneg (hκ0 n) (fun l => hw l n)
        fun h hh => ?_
      have h1 : ∑ l : Fin N, Γ.ν l * ‖inner ℂ ((hwm l n).toLp (w l n)) (hh.toLp h)‖ ^ 2
          ≤ (1 + ∑ l : Fin N, (2 * ‖(hwm l n).toLp (w l n) - (hG l).toLp (Γ.G l)‖
            + ‖(hwm l n).toLp (w l n) - (hG l).toLp (Γ.G l)‖ ^ 2)) * ‖hh.toLp h‖ ^ 2 :=
        bes he Γ.nonneg Γ.le_one N (fun l => (hwm l n).toLp (w l n)) (hh.toLp h)
      rw [← hκ n, nsq hh] at h1
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [inner_ip (hwm l n) hh]
    have h2 : c * vExc Ω ≤ seaEnergy d θ * volume.real Ω
        - ∑ l : Fin N, (θ * mass (((√(Γ.ν l / κ n) : ℝ) : ℂ) • w l n)
          - energy (((√(Γ.ν l / κ n) : ℝ) : ℂ) • w l n)) := H (Fin N) _ hB
    have h3 : ∑ l : Fin N, (θ * mass (((√(Γ.ν l / κ n) : ℝ) : ℂ) • w l n)
          - energy (((√(Γ.ν l / κ n) : ℝ) : ℂ) • w l n))
        = (κ n)⁻¹ * ∑ l : Fin N, Γ.ν l * (θ * mass (w l n) - energy (w l n)) :=
      scaled_sum (w := fun l : Fin N => w l n) Γ.nonneg (hκ0 n) (fun l => hw l n) θ
    rw [h3] at h2
    exact h2
  have hen : ∀ l, Tendsto (fun n => energy (w l n)) atTop (𝓝 (∑ i, ∫ x, ‖Γ.g l i x‖ ^ 2)) := by
    intro l
    have h1 : Tendsto (fun n => ∑ i, mass (pd i (w l n))) atTop
        (𝓝 (∑ i, ∫ x, ‖Γ.g l i x‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ =>
        massT (fun n => pd_ml (hw l n) i) (hg l i) (hw1 l i)
    exact h1.congr fun n => (energy_sum' (hw l n)).symm
  have hma : ∀ l, Tendsto (fun n => mass (w l n)) atTop (𝓝 1) := by
    intro l
    have h1 := massT (hwm l) (hG l) (hw0 l)
    rwa [hm l] at h1
  have hlim : Tendsto (fun n => seaEnergy d θ * volume.real Ω
      - (κ n)⁻¹ * ∑ l : Fin N, Γ.ν l * (θ * mass (w l n) - energy (w l n))) atTop
      (𝓝 (seaEnergy d θ * volume.real Ω
        - (1 : ℝ)⁻¹ * ∑ l : Fin N, Γ.ν l * (θ * 1 - ∑ i, ∫ x, ‖Γ.g l i x‖ ^ 2))) :=
    tendsto_const_nhds.sub ((hκ1.inv₀ one_ne_zero).mul (tendsto_finsetSum _ fun l _ =>
      (((hma l).const_mul θ).sub (hen l)).const_mul (Γ.ν l)))
  have hfin := ge_of_tendsto' hlim hstep
  rw [inv_one, one_mul] at hfin
  simpa only [mul_one] using hfin

private lemma vExc_nonneg' (Ω : Set (E d)) : 0 ≤ vExc Ω := by
  unfold vExc
  exact integral_nonneg fun z => measureReal_nonneg

private lemma excess_bound {Ω : Set (E d)} {c θ : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) 1)
    (H : ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G →
      c * vExc Ω ≤ seaEnergy d θ * volume.real Ω - ∑ l, (θ * mass (G l) - energy (G l)))
    (Γ : AdmissibleOp Ω) : c * vExc Ω ≤ Γ.excess θ := by
  have hs : Summable fun l => Γ.ν l * ((∑ i, ∫ x, ‖Γ.g l i x‖ ^ 2) - θ) := by
    refine Summable.of_norm_bounded Γ.summable fun l => ?_
    have h1 : 0 ≤ ∑ i, ∫ x, ‖Γ.g l i x‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Γ.nonneg l)]
    refine mul_le_mul_of_nonneg_left ?_ (Γ.nonneg l)
    rw [abs_le]
    constructor
    · linarith [hθ.2]
    · linarith [hθ.1]
  have ht := (hs.hasSum.tendsto_sum_nat).add_const (seaEnergy d θ * volume.real Ω)
  unfold AdmissibleOp.excess
  refine ge_of_tendsto' ht fun N => ?_
  have h1 := fin_bound H Γ N
  have h2 : ∑ l ∈ Finset.range N, Γ.ν l * ((∑ i, ∫ x, ‖Γ.g l i x‖ ^ 2) - θ)
      = -∑ l : Fin N, Γ.ν l * (θ - ∑ i, ∫ x, ‖Γ.g l i x‖ ^ 2) := by
    rw [Finset.sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  change c * vExc Ω ≤ (∑ l ∈ Finset.range N, Γ.ν l * ((∑ i, ∫ x, ‖Γ.g l i x‖ ^ 2) - θ))
    + seaEnergy d θ * volume.real Ω
  rw [h2]
  linarith

/-- **Lemma 2.1** of the paper, for `d ≥ 2`, `γ ≥ 1` and all nonempty open sets `Ω` of finite measure:
`𝒳_θ(Γ,Ω) ≥ c V(Ω)` for `1/2 ≤ θ ≤ 1` and all admissible `Γ`, and `𝒳_γ(Ω) ≥ c V(Ω)`. -/
theorem lemma_2_1 {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : ∃ c : ℝ, 0 < c ∧ ∀ Ω : Set (E d), IsOpen Ω → Ω.Nonempty →
    volume Ω ≠ ⊤ → (∀ θ ∈ Icc (1 / 2 : ℝ) 1, ∀ Γ : AdmissibleOp Ω, c * vExc Ω ≤ Γ.excess θ) ∧
      c * vExc Ω ≤ OptimalBalls.excess γ Ω := by
  have hd1 : 1 ≤ d := le_trans one_le_two hd
  obtain ⟨c₁, hc₁, h₁⟩ := surface_family (d := d) hd1
  obtain ⟨c₂, hc₂, h₂⟩ := excess_ge_vExc (d := d) hd1 hγ
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun Ω hΩ hne hvol => ⟨fun θ hθ Γ => ?_, ?_⟩⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (vExc_nonneg' Ω)) ?_
    refine excess_bound hθ ?_ Γ
    intro ι _ G hG
    exact h₁ θ hθ Ω hΩ.measurableSet hvol ι G hG
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (vExc_nonneg' Ω)) ?_
    exact h₂ Ω hΩ hne hvol

end OptimalBalls

end
