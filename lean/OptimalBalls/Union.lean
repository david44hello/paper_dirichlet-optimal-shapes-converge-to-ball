-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.CellPos

/-! # Disjoint unions and small cubes -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

private theorem ip_zero_left' (h : E d → ℂ) : ip (0 : E d → ℂ) h = 0 := by
  simp [ip]

private theorem mass_zero' : mass (0 : E d → ℂ) = 0 := by
  simp [mass]

private theorem energy_zero' : energy (0 : E d → ℂ) = 0 := by
  simp [energy, gradSq, pd]

private theorem mass_of_ip {u : E d → ℂ} (h : ip u u = 1) : mass u = 1 := by
  have e : ip u u = ((mass u : ℝ) : ℂ) := by
    unfold ip mass
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (starRingEnd ℂ) (u x) * u x = ((‖u x‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [e] at h
  exact_mod_cast h

private theorem testFun_mono {Ω Ω' : Set (E d)} (h : Ω ⊆ Ω') {u : E d → ℂ}
    (hu : u ∈ testFunctions Ω) : u ∈ testFunctions Ω' := by
  have hu' : ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω := hu
  have hv : ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω' :=
    ⟨hu'.1, hu'.2.1, hu'.2.2.trans h⟩
  exact hv

private theorem testFun_zero {Ω : Set (E d)} : (0 : E d → ℂ) ∈ testFunctions Ω :=
  (testFunctions Ω).zero_mem

private theorem testFun_eq_zero {Ω : Set (E d)} {u : E d → ℂ} (hu : u ∈ testFunctions Ω) {x : E d}
    (hx : x ∉ Ω) : u x = 0 := by
  have hu' : ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω := hu
  by_contra hne
  exact hx (hu'.2.2 (subset_tsupport u (Function.mem_support.2 hne)))

private theorem ip_eq_zero_of {u v : E d → ℂ} (h : ∀ x, u x = 0 ∨ v x = 0) : ip u v = 0 := by
  have e : (fun x => (starRingEnd ℂ) (u x) * v x) = fun _ => (0 : ℂ) := by
    funext x
    rcases h x with h | h <;> simp [h]
  unfold ip
  rw [e, integral_zero]

private theorem rieszMean_nonneg' (Ω : Set (E d)) (θ : ℝ) : 0 ≤ rieszMean 1 Ω θ := by
  simp only [rieszMean_eq_tsum]
  exact tsum_nonneg fun k => Real.rpow_nonneg (le_max_right _ _) _

private theorem mem_cube' {s : ℝ} {x : E d} : x ∈ cube d s ↔ ∀ i, |x i| < s := Iff.rfl

private theorem contDiff_coord (i : Fin d) : ContDiff ℝ ∞ (fun x : E d => x i) :=
  contDiff_euclidean.1 (show ContDiff ℝ ∞ (fun x : E d => x) from contDiff_id) i

private theorem isOpen_cube' (s : ℝ) : IsOpen (cube d s) := by
  have e : cube d s = ⋂ i, {x : E d | |x i| < s} := by
    ext x
    rw [mem_iInter]
    exact Iff.rfl
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (contDiff_coord i).continuous.abs continuous_const

private theorem isBounded_cube' (s : ℝ) : Bornology.IsBounded (cube d s) := by
  refine isBounded_iff_forall_norm_le.2 ⟨√(∑ _i : Fin d, s ^ 2), fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (mem_cube'.1 hx i).le 2

private theorem volume_cube' {s : ℝ} (hs : 0 ≤ s) :
    volume (cube d s) = ENNReal.ofReal ((2 * s) ^ d) := by
  have e : cube d s = (WithLp.ofLp : E d → Fin d → ℝ) ⁻¹' (Set.pi univ fun _ : Fin d => Ioo (-s) s) := by
    ext x
    constructor
    · intro h i _
      exact abs_lt.1 (mem_cube'.1 h i)
    · intro h
      exact mem_cube'.2 fun i => abs_lt.2 (h i (mem_univ i))
  have hm : MeasurableSet (Set.pi univ fun _ : Fin d => Ioo (-s) s) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have h1 := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hm.nullMeasurableSet
  have h2 := Real.volume_pi_Ioo (a := fun _ : Fin d => -s) (b := fun _ : Fin d => s)
  rw [e]
  refine h1.trans (h2.trans ?_)
  rw [ENNReal.ofReal_pow (show 0 ≤ 2 * s by linarith)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show s - -s = 2 * s by ring]

private theorem volumeReal_cube {s : ℝ} (hs : 0 ≤ s) : volume.real (cube d s) = (2 * s) ^ d := by
  rw [measureReal_def, volume_cube' hs, ENNReal.toReal_ofReal (pow_nonneg (show 0 ≤ 2 * s by linarith) d)]

private theorem integrable_cube {s : ℝ} (hs : 0 ≤ s) :
    Integrable ((cube d s).indicator (fun _ => (1 : ℝ))) := by
  refine (integrable_indicator_iff (isOpen_cube' s).measurableSet).2 (integrableOn_const ?_ ?_)
  · rw [volume_cube' hs]
    exact ENNReal.ofReal_ne_top
  · exact enorm_ne_top

private theorem integral_cube {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, (cube d s).indicator (fun _ => (1 : ℝ)) x = (2 * s) ^ d := by
  rw [integral_indicator_const _ (isOpen_cube' s).measurableSet, volumeReal_cube hs, smul_eq_mul, mul_one]

private theorem seaDensity_nonneg' (τ : ℝ) : 0 ≤ seaDensity d τ := by
  show 0 ≤ volume.real {ξ : E d | kin ξ < τ}
  exact measureReal_nonneg

private theorem abs_seaKinetic_le {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 2) :
    |seaKinetic d τ| ≤ 2 * seaDensity d 2 := by
  have sub : {ξ : E d | kin ξ < τ} ⊆ Metric.ball (0 : E d) 1 := by
    intro ξ hξ
    have h : (2 * Real.pi * ‖ξ‖) ^ 2 < τ := hξ
    rw [mem_ball_zero_iff]
    by_contra hc
    have hc' : 1 ≤ ‖ξ‖ := not_lt.1 hc
    have h3 := Real.pi_gt_three
    have h4 : 2 ≤ 2 * Real.pi * ‖ξ‖ := by
      have h0 := mul_nonneg (sub_nonneg.2 h3.le) (sub_nonneg.2 hc')
      nlinarith
    have h5 := hτ.2
    have h6 : (2 : ℝ) ^ 2 ≤ (2 * Real.pi * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
    linarith
  have fin : volume {ξ : E d | kin ξ < τ} < ⊤ := (measure_mono sub).trans_lt measure_ball_lt_top
  have h1 : ‖∫ ξ in {ξ : E d | kin ξ < τ}, kin ξ‖ ≤ τ * volume.real {ξ : E d | kin ξ < τ} := by
    refine norm_setIntegral_le_of_norm_le_const fin fun ξ hξ => ?_
    have k0 : 0 ≤ kin ξ := sq_nonneg _
    have k1 : kin ξ < τ := hξ
    rw [Real.norm_eq_abs, abs_of_nonneg k0]
    exact k1.le
  have h2 : |seaKinetic d τ| ≤ τ * seaDensity d τ := h1
  have h3 : seaDensity d τ ≤ seaDensity d 2 := seaDensity_mono hτ.2
  have h4 : 0 ≤ seaDensity d τ := seaDensity_nonneg' τ
  exact h2.trans (mul_le_mul hτ.2 h3 h4 (by norm_num))

theorem translate_achieves {Ω : Set (E d)} {T K : ℝ} (y : E d) (h : Achieves Ω T K) :
    Achieves (translate Ω y) T K := by
  intro θ
  have e : rieszMean 1 (translate Ω y) θ = rieszMean 1 Ω θ := by
    simp only [rieszMean_eq_tsum]
    simp only [eigenvalue_translate]
  rw [e]
  exact h θ

private theorem sum_max_le (hd : 1 ≤ d) {Ω : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι] {G : ι → E d → ℂ} (hmem : ∀ l, G l ∈ testFunctions Ω)
    (horth : ∀ k l, ip (G k) (G l) = Set.indicator {k} (fun _ => 1) l) (θ : ℝ) :
    ∑ l, max (θ - energy (G l)) 0 ≤ rieszMean 1 Ω θ := by
  classical
  have B := isBessel_of_orthonormal hmem horth
  have B' : IsBessel Ω (fun l => if energy (G l) < θ then G l else 0) := by
    refine ⟨fun l => ?_, fun h hh => ?_⟩
    · show (if energy (G l) < θ then G l else 0) ∈ testFunctions Ω
      split_ifs
      · exact hmem l
      · exact testFun_zero
    · refine le_trans (Finset.sum_le_sum fun l _ => ?_) (B.bessel h hh)
      show ‖ip (if energy (G l) < θ then G l else 0) h‖ ^ 2 ≤ ‖ip (G l) h‖ ^ 2
      split_ifs
      · exact le_rfl
      · rw [ip_zero_left', norm_zero, zero_pow two_ne_zero]
        exact sq_nonneg _
  have key := IsBessel.le_rieszMean hd hΩ hne hvol B' θ
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) key
  show max (θ - energy (G l)) 0 = θ * mass (if energy (G l) < θ then G l else 0)
    - energy (if energy (G l) < θ then G l else 0)
  have hm : mass (G l) = 1 := mass_of_ip (by rw [horth l l]; simp)
  split_ifs with hl
  · rw [hm, mul_one, max_eq_left (by linarith)]
  · have hl' := not_lt.1 hl
    rw [mass_zero', energy_zero', max_eq_right (by linarith), mul_zero, sub_zero]

theorem rieszMean_union_ge (hd : 1 ≤ d) {Ω Ω' : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hvol : volume Ω ≠ ⊤)
    (hΩ' : IsOpen Ω') (hne' : Ω'.Nonempty) (hvol' : volume Ω' ≠ ⊤) (hdisj : Disjoint Ω Ω') (θ : ℝ) :
    rieszMean 1 Ω θ + rieszMean 1 Ω' θ ≤ rieszMean 1 (Ω ∪ Ω') θ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, v, hv, ho, h⟩ := exists_nearly_optimal hd hΩ hne hvol θ (half_pos hε)
  obtain ⟨N', v', hv', ho', h'⟩ := exists_nearly_optimal hd hΩ' hne' hvol' θ (half_pos hε)
  have hmem : ∀ l : Fin N ⊕ Fin N', Sum.elim v v' l ∈ testFunctions (Ω ∪ Ω') := by
    rintro (k | k)
    · exact testFun_mono subset_union_left (hv k)
    · exact testFun_mono subset_union_right (hv' k)
  have hdis : ∀ (k : Fin N) (l : Fin N') (x : E d), v k x = 0 ∨ v' l x = 0 := by
    intro k l x
    by_cases hx : x ∈ Ω
    · exact Or.inr (testFun_eq_zero (hv' l) (Set.disjoint_left.1 hdisj hx))
    · exact Or.inl (testFun_eq_zero (hv k) hx)
  have horth : ∀ k l : Fin N ⊕ Fin N',
      ip (Sum.elim v v' k) (Sum.elim v v' l) = Set.indicator {k} (fun _ => 1) l := by
    rintro (k | k) (l | l)
    · show ip (v k) (v l) = _
      rw [ho k l]
      by_cases hkl : l = k <;> simp [Set.indicator, hkl]
    · show ip (v k) (v' l) = _
      rw [ip_eq_zero_of (hdis k l)]
      simp [Set.indicator]
    · show ip (v' k) (v l) = _
      rw [ip_eq_zero_of fun x => (hdis l k x).symm]
      simp [Set.indicator]
    · show ip (v' k) (v' l) = _
      rw [ho' k l]
      by_cases hkl : l = k <;> simp [Set.indicator, hkl]
  have hvolU : volume (Ω ∪ Ω') ≠ ⊤ := (measure_union_lt_top hvol.lt_top hvol'.lt_top).ne
  have key := sum_max_le hd (hΩ.union hΩ') (hne.mono subset_union_left) hvolU hmem horth θ
  rw [Fintype.sum_sum_type] at key
  have key' : ∑ k, max (θ - energy (v k)) 0 + ∑ k, max (θ - energy (v' k)) 0
      ≤ rieszMean 1 (Ω ∪ Ω') θ := key
  have h1 := h θ le_rfl
  have h2 := h' θ le_rfl
  linarith

theorem achieves_union (hd : 1 ≤ d) {Ω Ω' : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hvol : volume Ω ≠ ⊤)
    (hΩ' : IsOpen Ω') (hne' : Ω'.Nonempty) (hvol' : volume Ω' ≠ ⊤) (hdisj : Disjoint Ω Ω') {T K T' K' : ℝ}
    (h : Achieves Ω T K) (h' : Achieves Ω' T' K') : Achieves (Ω ∪ Ω') (T + T') (K + K') := by
  intro θ
  have h1 := rieszMean_union_ge hd hΩ hne hvol hΩ' hne' hvol' hdisj θ
  have h2 := h θ
  have h3 := h' θ
  have e : θ * (T + T') - (K + K') = (θ * T - K) + (θ * T' - K') := by ring
  rw [e]
  linarith

theorem excess_union_le {γ : ℝ} (hd : 1 ≤ d) (hγ : 1 ≤ γ) {Ω Ω' : Set (E d)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hvol : volume Ω ≠ ⊤) (hΩ' : IsOpen Ω') (hne' : Ω'.Nonempty) (hvol' : volume Ω' ≠ ⊤) (hdisj : Disjoint Ω Ω') :
    excess γ (Ω ∪ Ω') ≤ excess γ Ω + excess γ Ω' := by
  have hvolU : volume (Ω ∪ Ω') ≠ ⊤ := (measure_union_lt_top hvol.lt_top hvol'.lt_top).ne
  obtain ⟨I1, e1⟩ := excess_eq hd hγ hΩ hne hvol
  obtain ⟨I2, e2⟩ := excess_eq hd hγ hΩ' hne' hvol'
  obtain ⟨I3, e3⟩ := excess_eq hd hγ (hΩ.union hΩ') (hne.mono subset_union_left) hvolU
  have hv : volume.real (Ω ∪ Ω') = volume.real Ω + volume.real Ω' :=
    measureReal_union hdisj hΩ'.measurableSet hvol hvol'
  rw [e1, e2, e3, ← integral_add I1 I2]
  refine integral_mono I3 (I1.add I2) fun θ => ?_
  show seaEnergy d θ * volume.real (Ω ∪ Ω') - rieszMean 1 (Ω ∪ Ω') θ
    ≤ (seaEnergy d θ * volume.real Ω - rieszMean 1 Ω θ)
      + (seaEnergy d θ * volume.real Ω' - rieszMean 1 Ω' θ)
  have h1 := rieszMean_union_ge hd hΩ hne hvol hΩ' hne' hvol' hdisj θ
  rw [hv, mul_add]
  linarith

private theorem mul_lip {a b a' b' A B : ℝ} (ha : |a| ≤ 1) (hb' : |b'| ≤ 1) (hA : |a - a'| ≤ A)
    (hB : |b - b'| ≤ B) : |a * b - a' * b'| ≤ A + B := by
  have e : a * b - a' * b' = (a - a') * b' + a * (b - b') := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb').trans hA
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hB

private theorem abs_prod_le {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i, |f i| ≤ 1) :
    |∏ i ∈ s, f i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h i)).trans ih

private theorem prod_lip {ι : Type} (s : Finset ι) (f g : ι → ℝ) {L : ℝ} (hf : ∀ i, |f i| ≤ 1)
    (hg : ∀ i, |g i| ≤ 1) (h : ∀ i, |f i - g i| ≤ L) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * L := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine (mul_lip (hf i) (abs_prod_le s g hg) (h i) ih).trans (le_of_eq ?_)
    push_cast
    ring

private theorem pow_diff_le {l : ℝ} (hl : 2 ≤ l) (n : ℕ) :
    l ^ (n + 1) - (l - 2) ^ (n + 1) ≤ 2 * ((n : ℝ) + 1) * l ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (l - 2) ^ (n + 1) ≤ l ^ (n + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
    have h2 := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ l by linarith)
    have e1 : l ^ (n + 1 + 1) - (l - 2) ^ (n + 1 + 1)
        = l * (l ^ (n + 1) - (l - 2) ^ (n + 1)) + 2 * (l - 2) ^ (n + 1) := by ring
    have e2 : 2 * (((n + 1 : ℕ) : ℝ) + 1) * l ^ (n + 1)
        = l * (2 * ((n : ℝ) + 1) * l ^ n) + 2 * l ^ (n + 1) := by
      push_cast
      ring
    rw [e1, e2]
    linarith

private theorem pow_diff_le' (hd : 1 ≤ d) {l : ℝ} (hl : 2 ≤ l) :
    l ^ d - (l - 2) ^ d ≤ 2 * (d : ℝ) * l ^ (d - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h := pow_diff_le hl n
  rw [Nat.add_sub_cancel]
  push_cast
  exact h

private theorem factor_lip {L : ℝ} (hL : 0 < L) (hw : ∀ a b, |wall a - wall b| ≤ L * |a - b|)
    (wa : ∀ t, |wall t| ≤ 1) (r : ℝ) (a b n : ℝ) (h : |a - b| ≤ n) :
    |wall (a - r) * wall (-a - r) - wall (b - r) * wall (-b - r)| ≤ (L + L) * n := by
  have h1 : |wall (a - r) - wall (b - r)| ≤ L * n := by
    refine (hw _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    rw [show a - r - (b - r) = a - b by ring]
    exact h
  have h2 : |wall (-a - r) - wall (-b - r)| ≤ L * n := by
    refine (hw _ _).trans (mul_le_mul_of_nonneg_left ?_ hL.le)
    rw [show -a - r - (-b - r) = -(a - b) by ring, abs_neg]
    exact h
  refine (mul_lip (wa _) (wa _) h1 h2).trans (le_of_eq ?_)
  ring

private theorem factor_zero {r a : ℝ} (h : wall (a - r) * wall (-a - r) ≠ 0) : |a| ≤ r - 1 / 2 := by
  have h1 : a - r < -(1 / 2) := by
    by_contra hc
    exact h (by rw [wall_eq_zero (not_lt.1 hc), zero_mul])
  have h2 : -a - r < -(1 / 2) := by
    by_contra hc
    exact h (by rw [wall_eq_zero (not_lt.1 hc), mul_zero])
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem factor_one {r a : ℝ} (h : |a| < r - 1) : wall (a - r) * wall (-a - r) = 1 := by
  have h0 := abs_lt.1 h
  have h1 : a - r ≤ -1 := by linarith [h0.2]
  have h2 : -a - r ≤ -1 := by linarith [h0.1]
  rw [wall_eq_one h1, wall_eq_one h2, mul_one]

private theorem trial_arith {k D X a b m e : ℝ} (hk : 0 ≤ k) (hX : 0 ≤ X) (hD : 0 ≤ D)
    (h : a - b ≤ 2 * D * X) (m1 : m ≤ a) (m2 : b ≤ m) (e0 : 0 ≤ e) (e1 : e ≤ k * (a - b)) :
    |m - a| ≤ (1 + k) * (2 * D) * X ∧ |e| ≤ (1 + k) * (2 * D) * X := by
  have hY : 0 ≤ 2 * D * X := mul_nonneg (by linarith) hX
  have hkY : 0 ≤ k * (2 * D * X) := mul_nonneg hk hY
  have h2 := mul_le_mul_of_nonneg_left h hk
  have e : (1 + k) * (2 * D) * X = 2 * D * X + k * (2 * D * X) := by ring
  rw [e]
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

private theorem gradSq_eq_zero {Ψ : E d → ℝ} {x : E d} (h : fderiv ℝ Ψ x = 0) : gradSq Ψ x = 0 := by
  simp [gradSq, pd, h]

private theorem gradSq_le {Ψ : E d → ℝ} {x : E d} {M : ℝ} (h : ‖fderiv ℝ Ψ x‖ ≤ M) :
    gradSq Ψ x ≤ (d : ℝ) * M ^ 2 := by
  have hi : ∀ i, ‖pd i Ψ x‖ ^ 2 ≤ M ^ 2 := by
    intro i
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 : ‖fderiv ℝ Ψ x (EuclideanSpace.single i (1 : ℝ))‖
        ≤ ‖fderiv ℝ Ψ x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : E d)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖(EuclideanSpace.single i (1 : ℝ) : E d)‖ = 1 := by simp
    rw [h2, mul_one] at h1
    exact h1.trans h
  calc gradSq Ψ x ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = (d : ℝ) * M ^ 2 := by simp

/-- The profile `Ψ` of the plan. -/
private theorem exists_profile (d : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ l : ℝ, 4 < l → ∃ Ψ : E d → ℝ, ContDiff ℝ ∞ Ψ ∧
    HasCompactSupport Ψ ∧ tsupport Ψ ⊆ cube d (l / 2) ∧ (∀ x, |Ψ x| ≤ 1) ∧
    (∀ x ∈ cube d (l / 2 - 1), Ψ x = 1) ∧ ∀ x, ‖fderiv ℝ Ψ x‖ ≤ M := by
  obtain ⟨L, hL, hw⟩ := deriv_wall_bound
  have hdiff : Differentiable ℝ wall := contDiff_wall.differentiable (by simp)
  have wlip : ∀ a b, |wall a - wall b| ≤ L * |a - b| := by
    intro a b
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := wall) (C := L) (s := univ)
      (x := b) (y := a) (fun x _ => hdiff x)
      (fun x _ => by rw [Real.norm_eq_abs]; exact (hw x).1) convex_univ (mem_univ b) (mem_univ a)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have wa : ∀ t, |wall t| ≤ 1 := fun t => abs_le.2 ⟨by linarith [wall_nonneg t], wall_le_one t⟩
  refine ⟨(d : ℝ) * (L + L), mul_nonneg (Nat.cast_nonneg d) (by linarith), fun l hl => ?_⟩
  have fa : ∀ (x : E d) (i : Fin d), |wall (x i - l / 2) * wall (-x i - l / 2)| ≤ 1 := by
    intro x i
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wa _)).trans (wa _)
  have fl : ∀ (x y : E d) (i : Fin d), |wall (x i - l / 2) * wall (-x i - l / 2)
      - wall (y i - l / 2) * wall (-y i - l / 2)| ≤ (L + L) * ‖x - y‖ := by
    intro x y i
    refine factor_lip hL wlip wa _ _ _ _ ?_
    have h : ‖(x - y) i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
    rw [Real.norm_eq_abs] at h
    exact h
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : E d → ℝ, Ψ = fun x => ∏ i, wall (x i - l / 2) * wall (-x i - l / 2) := ⟨_, rfl⟩
  have hx : ∀ x, Ψ x = ∏ i, wall (x i - l / 2) * wall (-x i - l / 2) := fun x => by rw [hΨ]
  have sm : ContDiff ℝ ∞ Ψ := by
    rw [hΨ]
    refine contDiff_prod fun i _ => ?_
    exact (contDiff_wall.comp ((contDiff_coord i).sub contDiff_const)).mul
      (contDiff_wall.comp ((contDiff_coord i).neg.sub contDiff_const))
  have hne0 : ∀ x, Ψ x ≠ 0 → ∀ i, |x i| ≤ l / 2 - 1 / 2 := by
    intro x h i
    refine factor_zero fun h0 => h ?_
    rw [hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  have ts : ∀ x ∈ tsupport Ψ, ∀ i, |x i| ≤ l / 2 - 1 / 2 := by
    have hc : IsClosed {x : E d | ∀ i, |x i| ≤ l / 2 - 1 / 2} := by
      have e : {x : E d | ∀ i, |x i| ≤ l / 2 - 1 / 2} = ⋂ i, {x : E d | |x i| ≤ l / 2 - 1 / 2} := by
        ext x
        rw [mem_iInter]
        exact Iff.rfl
      rw [e]
      exact isClosed_iInter fun i => isClosed_le (contDiff_coord i).continuous.abs continuous_const
    have hs : Function.support Ψ ⊆ {x : E d | ∀ i, |x i| ≤ l / 2 - 1 / 2} :=
      fun x h => hne0 x (Function.mem_support.1 h)
    have h := closure_minimal hs hc
    exact fun x hx => h hx
  have tsQ : tsupport Ψ ⊆ cube d (l / 2) := by
    intro x h
    refine mem_cube'.2 fun i => ?_
    have := ts x h i
    linarith
  refine ⟨Ψ, sm, ?_, tsQ, ?_, ?_, ?_⟩
  · exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport Ψ) ((isBounded_cube' _).subset tsQ)
  · intro x
    rw [hx]
    exact abs_prod_le _ _ (fa x)
  · intro x h
    rw [hx]
    exact Finset.prod_eq_one fun i _ => factor_one (mem_cube'.1 h i)
  · intro x
    refine norm_fderiv_le_of_lip' ℝ (mul_nonneg (Nat.cast_nonneg d) (by linarith))
      (Eventually.of_forall fun y => ?_)
    show ‖Ψ y - Ψ x‖ ≤ (d : ℝ) * (L + L) * ‖y - x‖
    rw [Real.norm_eq_abs, hx y, hx x]
    refine (prod_lip Finset.univ _ _ (fa y) (fa x) (fl y x)).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    ring

private theorem cube_trial (hd : 1 ≤ d) : ∃ B : ℝ, 0 ≤ B ∧ ∀ l : ℝ, 4 < l → ∃ Ψ : E d → ℝ, ContDiff ℝ ∞ Ψ ∧
    HasCompactSupport Ψ ∧ tsupport Ψ ⊆ cube d (l / 2) ∧ (∀ x, Ψ x ^ 2 ≤ 1) ∧
    |mass Ψ - l ^ d| ≤ B * l ^ (d - 1) ∧ |energy Ψ| ≤ B * l ^ (d - 1) := by
  obtain ⟨M, hM, H⟩ := exists_profile d
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hK : 0 ≤ (d : ℝ) * M ^ 2 := mul_nonneg hd0 (sq_nonneg M)
  refine ⟨(1 + (d : ℝ) * M ^ 2) * (2 * d), mul_nonneg (by linarith) (by linarith), fun l hl => ?_⟩
  obtain ⟨Ψ, sm, cs, ts, le1, one, gr⟩ := H l hl
  have sq1 : ∀ x, Ψ x ^ 2 ≤ 1 := by
    intro x
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (le1 x)
  have sQ : 0 ≤ l / 2 := by linarith
  have sP : 0 ≤ l / 2 - 1 := by linarith
  have out : ∀ x, x ∉ cube d (l / 2) → Ψ x = 0 := by
    intro x h
    by_contra hne
    exact h (ts (subset_tsupport Ψ (Function.mem_support.2 hne)))
  have PQ : ∀ x, x ∈ cube d (l / 2 - 1) → x ∈ cube d (l / 2) := by
    intro x h
    refine mem_cube'.2 fun i => ?_
    have := mem_cube'.1 h i
    linarith
  have iQ : ∫ x, (cube d (l / 2)).indicator (fun _ => (1 : ℝ)) x = l ^ d := by
    rw [integral_cube sQ, show 2 * (l / 2) = l by ring]
  have iP : ∫ x, (cube d (l / 2 - 1)).indicator (fun _ => (1 : ℝ)) x = (l - 2) ^ d := by
    rw [integral_cube sP, show 2 * (l / 2 - 1) = l - 2 by ring]
  have IΨ : Integrable (fun x => ‖Ψ x‖ ^ 2) := by
    have c : HasCompactSupport ((fun t : ℝ => ‖t‖ ^ 2) ∘ Ψ) := cs.comp_left (by simp)
    exact (sm.continuous.norm.pow 2).integrable_of_hasCompactSupport c
  have m1 : mass Ψ ≤ l ^ d := by
    rw [← iQ]
    unfold mass
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (integrable_cube sQ)
      (Eventually.of_forall fun x => ?_)
    · show (0 : ℝ) ≤ ‖Ψ x‖ ^ 2
      exact sq_nonneg _
    · show ‖Ψ x‖ ^ 2 ≤ (cube d (l / 2)).indicator (fun _ => (1 : ℝ)) x
      rw [Real.norm_eq_abs, sq_abs]
      by_cases h : x ∈ cube d (l / 2)
      · rw [indicator_of_mem h]
        exact sq1 x
      · rw [indicator_of_notMem h, out x h]
        simp
  have m2 : (l - 2) ^ d ≤ mass Ψ := by
    rw [← iP]
    unfold mass
    refine integral_mono (integrable_cube sP) IΨ fun x => ?_
    show (cube d (l / 2 - 1)).indicator (fun _ => (1 : ℝ)) x ≤ ‖Ψ x‖ ^ 2
    by_cases h : x ∈ cube d (l / 2 - 1)
    · rw [indicator_of_mem h, one x h]
      simp
    · rw [indicator_of_notMem h]
      exact sq_nonneg _
  have e0 : 0 ≤ energy Ψ := by
    unfold energy
    refine integral_nonneg fun x => ?_
    show (0 : ℝ) ≤ ∑ i, ‖pd i Ψ x‖ ^ 2
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have e1 : energy Ψ ≤ (d : ℝ) * M ^ 2 * (l ^ d - (l - 2) ^ d) := by
    have ig : ∫ x, (d : ℝ) * M ^ 2 * ((cube d (l / 2)).indicator (fun _ => (1 : ℝ)) x
        - (cube d (l / 2 - 1)).indicator (fun _ => (1 : ℝ)) x)
        = (d : ℝ) * M ^ 2 * (l ^ d - (l - 2) ^ d) := by
      rw [integral_const_mul, integral_sub (integrable_cube sQ) (integrable_cube sP), iQ, iP]
    rw [← ig]
    unfold energy
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
      (((integrable_cube sQ).sub (integrable_cube sP)).const_mul _) (Eventually.of_forall fun x => ?_)
    · show (0 : ℝ) ≤ ∑ i, ‖pd i Ψ x‖ ^ 2
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    · show gradSq Ψ x ≤ (d : ℝ) * M ^ 2 * ((cube d (l / 2)).indicator (fun _ => (1 : ℝ)) x
        - (cube d (l / 2 - 1)).indicator (fun _ => (1 : ℝ)) x)
      by_cases hP : x ∈ cube d (l / 2 - 1)
      · have ev : Ψ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.eventuallyEq_of_mem ((isOpen_cube' (l / 2 - 1)).mem_nhds hP) one
        have fd : fderiv ℝ Ψ x = 0 := by
          rw [ev.fderiv_eq]
          simp
        rw [indicator_of_mem hP, indicator_of_mem (PQ x hP), gradSq_eq_zero fd]
        simp
      · rw [indicator_of_notMem hP]
        by_cases hQ : x ∈ cube d (l / 2)
        · rw [indicator_of_mem hQ, sub_zero, mul_one]
          exact gradSq_le (gr x)
        · have fd : fderiv ℝ Ψ x = 0 := fderiv_of_notMem_tsupport ℝ fun h => hQ (ts h)
          rw [indicator_of_notMem hQ, gradSq_eq_zero fd]
          simp
  have pd' := pow_diff_le' hd (show 2 ≤ l by linarith)
  exact ⟨Ψ, sm, cs, ts, sq1, trial_arith hK (pow_nonneg (by linarith) _) hd0 pd' m1 m2 e0 e1⟩

private theorem final_arith {r B D X Y c : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B) (hD : 0 ≤ D) (hX : 1 ≤ X)
    (hY : Y ≤ X) (hc : c ≤ r * (2 * D) ∨ c ≤ r * (3 * B * Y)) :
    c ≤ (1 + r * (2 * D + 3 * B)) * X := by
  have h1 : 0 ≤ r * B * (X - Y) := mul_nonneg (mul_nonneg hr hB) (by linarith)
  have h2 : 0 ≤ r * D * (X - 1) := mul_nonneg (mul_nonneg hr hD) (by linarith)
  have h3 : 0 ≤ r * D := mul_nonneg hr hD
  have h4 : 0 ≤ r * B * X := mul_nonneg (mul_nonneg hr hB) (by linarith)
  rcases hc with hc | hc <;> nlinarith

/-- A cube of volume `v` has an excess of at most the order `(1+v)^{1-1/d}`. -/
theorem small_cube (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → ∃ Q : Set (E d), IsOpen Q ∧ Q.Nonempty ∧
    Bornology.IsBounded Q ∧ volume Q = ENNReal.ofReal v ∧
    ∀ τ ∈ Ioc (0 : ℝ) 2, ∃ T K : ℝ, Achieves Q T K ∧
      |T - seaDensity d τ * v| ≤ C * (1 + v) ^ (1 - 1 / (d : ℝ)) ∧
      |K - seaKinetic d τ * v| ≤ C * (1 + v) ^ (1 - 1 / (d : ℝ)) := by
  obtain ⟨B, hB, hT⟩ := cube_trial hd
  have r0 : 0 ≤ seaDensity d 2 := seaDensity_nonneg' 2
  have D0 : (0 : ℝ) ≤ 4 ^ d := pow_nonneg (by norm_num) d
  have C0 : 0 ≤ seaDensity d 2 * (2 * 4 ^ d + 3 * B) := mul_nonneg r0 (by linarith)
  refine ⟨1 + seaDensity d 2 * (2 * 4 ^ d + 3 * B), by linarith, fun v hv => ?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = v ^ (1 / (d : ℝ)) := ⟨_, rfl⟩
  have l0 : 0 < l := by
    rw [hl]
    exact Real.rpow_pos_of_pos hv _
  have ld : l ^ d = v := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul hv.le, one_div, inv_mul_cancel₀ hd0, Real.rpow_one]
  have he : 0 ≤ 1 - 1 / (d : ℝ) := by
    have h : 1 / (d : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hd1
    linarith
  have hX1 : 1 ≤ (1 + v) ^ (1 - 1 / (d : ℝ)) := Real.one_le_rpow (by linarith) he
  have hX : l ^ (d - 1) ≤ (1 + v) ^ (1 - 1 / (d : ℝ)) := by
    have e2 : 1 / (d : ℝ) * ((d : ℝ) - 1) = 1 - 1 / (d : ℝ) := by field_simp
    have e : l ^ (d - 1) = v ^ (1 - 1 / (d : ℝ)) := by
      rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul hv.le, Nat.cast_sub hd, Nat.cast_one, e2]
    rw [e]
    exact Real.rpow_le_rpow hv.le (by linarith) he
  have hY : 0 ≤ l ^ (d - 1) := pow_nonneg l0.le _
  generalize (1 + v) ^ (1 - 1 / (d : ℝ)) = X at hX1 hX ⊢
  have hne : (cube d (l / 2)).Nonempty := by
    refine ⟨0, mem_cube'.2 fun i => ?_⟩
    have h : (0 : E d) i = 0 := rfl
    rw [h, abs_zero]
    linarith
  have hvolQ : volume (cube d (l / 2)) = ENNReal.ofReal v := by
    rw [volume_cube' (by linarith), show 2 * (l / 2) = l by ring, ld]
  refine ⟨cube d (l / 2), isOpen_cube' _, hne, isBounded_cube' _, hvolQ, fun τ hτ => ?_⟩
  have s0 : 0 ≤ seaDensity d τ := seaDensity_nonneg' τ
  have s1 : seaDensity d τ ≤ seaDensity d 2 := seaDensity_mono hτ.2
  have t1 : |seaKinetic d τ| ≤ 2 * seaDensity d 2 := abs_seaKinetic_le hτ
  by_cases h4 : l ≤ 4
  · have v4 : v ≤ 4 ^ d := by
      rw [← ld]
      exact pow_le_pow_left₀ l0.le h4 d
    have p : seaDensity d 2 * v ≤ seaDensity d 2 * 4 ^ d := mul_le_mul_of_nonneg_left v4 r0
    have p0 : 0 ≤ seaDensity d 2 * 4 ^ d := mul_nonneg r0 D0
    refine ⟨0, 0, fun θ => ?_, final_arith r0 hB D0 hX1 hX (Or.inl ?_),
      final_arith r0 hB D0 hX1 hX (Or.inl ?_)⟩
    · rw [mul_zero, sub_zero]
      exact rieszMean_nonneg' _ θ
    · rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg s0, abs_of_pos hv]
      have := mul_le_mul_of_nonneg_right s1 hv.le
      linarith
    · rw [zero_sub, abs_neg, abs_mul, abs_of_pos hv]
      have := mul_le_mul_of_nonneg_right t1 hv.le
      linarith
  · obtain ⟨Ψ, sm, cs, ts, sq1, hm, hen⟩ := hT l (not_le.1 h4)
    rw [ld] at hm
    have hBY : 0 ≤ B * l ^ (d - 1) := mul_nonneg hB hY
    refine ⟨seaDensity d τ * mass Ψ, seaDensity d τ * energy Ψ + seaKinetic d τ * mass Ψ, fun θ => ?_,
      final_arith r0 hB D0 hX1 hX (Or.inr ?_), final_arith r0 hB D0 hX1 hX (Or.inr ?_)⟩
    · have hfin : volume (cube d (l / 2)) ≠ ⊤ := by
        rw [hvolQ]
        exact ENNReal.ofReal_ne_top
      have key := trial_le_rieszMean hd (isOpen_cube' (l / 2)) hne hfin (ι := Fin 0)
        (G := fun _ => (0 : E d → ℂ)) (fun k => k.elim0) sm cs ts (fun h _ => by
          rw [Finset.univ_eq_empty, Finset.sum_empty]
          refine integral_nonneg fun x => ?_
          show (0 : ℝ) ≤ (1 - Ψ x ^ 2) * ‖h x‖ ^ 2
          exact mul_nonneg (by linarith [sq1 x]) (sq_nonneg _)) θ τ hτ.1
      rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at key
      have e : θ * (seaDensity d τ * mass Ψ) - (seaDensity d τ * energy Ψ + seaKinetic d τ * mass Ψ)
          = seaDensity d τ * (θ * mass Ψ - energy Ψ) - seaKinetic d τ * mass Ψ := by ring
      rw [e]
      exact key
    · rw [← mul_sub, abs_mul, abs_of_nonneg s0]
      have h1 := mul_le_mul s1 hm (abs_nonneg _) r0
      have h2 := mul_nonneg r0 hBY
      linarith
    · have e : seaDensity d τ * energy Ψ + seaKinetic d τ * mass Ψ - seaKinetic d τ * v
          = seaDensity d τ * energy Ψ + seaKinetic d τ * (mass Ψ - v) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg s0]
      have h1 := mul_le_mul s1 hen (abs_nonneg _) r0
      have h2 := mul_le_mul t1 hm (abs_nonneg _) (by linarith)
      linarith

end OptimalBalls

end
