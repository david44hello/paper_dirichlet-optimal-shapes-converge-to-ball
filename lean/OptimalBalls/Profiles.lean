-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.LowerCubes
public import OptimalBalls.Perimeter

/-! # Proposition 4.1 of the paper with several profiles -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-! ### Sets: translations and dilations -/

private theorem prof_measurable_translate {A : Set (E d)} (hA : MeasurableSet A) (z : E d) :
    MeasurableSet (translate A z) :=
  (measurable_id.sub_const z) hA

private theorem prof_real_translate (A : Set (E d)) (z : E d) :
    volume.real (translate A z) = volume.real A := by
  rw [measureReal_def, measureReal_def, volume_translate]

private theorem prof_dilate_translate {R : ℝ} (hR : 0 < R) (A : Set (E d)) (z : E d) :
    dilate R (translate A z) = translate (dilate R A) (R • z) := by
  ext x
  change R⁻¹ • x - z ∈ A ↔ R⁻¹ • (x - R • z) ∈ A
  rw [smul_sub, inv_smul_smul₀ hR.ne']

private theorem prof_translate_comm (A : Set (E d)) (z w : E d) :
    translate (translate A w) z = translate (translate A z) w := by
  ext x
  change x - z - w ∈ A ↔ x - w - z ∈ A
  rw [sub_right_comm]

private theorem prof_vExc_translate (A : Set (E d)) (w : E d) : vExc (translate A w) = vExc A := by
  have h : ∀ z : E d, volume.real (symmDiff (translate A w) (translate (translate A w) z))
      = volume.real (symmDiff A (translate A z)) := by
    intro z
    rw [prof_translate_comm A z w]
    exact prof_real_translate (symmDiff A (translate A z)) w
  unfold vExc
  simp only [h]

private theorem prof_dilate_inv {R : ℝ} (hR : 0 < R) (A : Set (E d)) : dilate R⁻¹ (dilate R A) = A := by
  ext x
  change R⁻¹ • ((R⁻¹)⁻¹ • x) ∈ A ↔ x ∈ A
  rw [inv_inv, inv_smul_smul₀ hR.ne']

private theorem prof_closedCubeAt_add (p z : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    closedCubeAt (p + z) U r = {x | x - z ∈ closedCubeAt p U r} := by
  ext x
  have h : x - (p + z) = x - z - p := by abel
  change (∀ i, |U.symm (x - (p + z)) i| ≤ r) ↔ ∀ i, |U.symm (x - z - p) i| ≤ r
  rw [h]

private theorem prof_cube_volume [NeZero d] (Om : Set (E d)) (p z : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    volume.real (cubeAt (p + z) U r ∩ symmDiff Om (halfAt (p + z) U))
      = volume.real (cubeAt p U r ∩ symmDiff (translate Om (-z)) (halfAt p U)) := by
  rw [← prof_real_translate (cubeAt p U r ∩ symmDiff (translate Om (-z)) (halfAt p U)) z]
  congr 1
  ext x
  have h : x - (p + z) = x - z - p := by abel
  have h' : x - z - -z = x := by abel
  have h1 : x ∈ cubeAt (p + z) U r ↔ x - z ∈ cubeAt p U r := by
    change U.symm (x - (p + z)) ∈ cube d r ↔ U.symm (x - z - p) ∈ cube d r
    rw [h]
  have h2 : x ∈ halfAt (p + z) U ↔ x - z ∈ halfAt p U := by
    change U.symm (x - (p + z)) ∈ halfSpace d ↔ U.symm (x - z - p) ∈ halfSpace d
    rw [h]
  have h3 : x ∈ Om ↔ x - z ∈ translate Om (-z) := by
    change x ∈ Om ↔ x - z - -z ∈ Om
    rw [h']
  change (x ∈ cubeAt (p + z) U r ∧ (x ∈ Om ∧ x ∉ halfAt (p + z) U ∨ x ∈ halfAt (p + z) U ∧ x ∉ Om)) ↔
    (x - z ∈ cubeAt p U r ∧ (x - z ∈ translate Om (-z) ∧ x - z ∉ halfAt p U ∨
      x - z ∈ halfAt p U ∧ x - z ∉ translate Om (-z)))
  rw [h1, h2, h3]

private theorem prof_measurable_closedCubeAt (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    MeasurableSet (closedCubeAt p U r) := by
  have h : closedCubeAt p U r = ⋂ i, {y : E d | |U.symm (y - p) i| ≤ r} := by
    ext y
    rw [mem_iInter]
    rfl
  rw [h]
  refine MeasurableSet.iInter fun i => IsClosed.measurableSet (isClosed_le ?_ continuous_const)
  have h1 : Continuous fun y : E d => U.symm (y - p) :=
    U.symm.continuous.comp (continuous_id.sub continuous_const)
  first
    | exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h1).abs
    | fun_prop
    | exact ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp h1)).abs

private theorem prof_cube_subset_ball (p : E d) (U : E d ≃ₗᵢ[ℝ] E d) (r : ℝ) :
    ∃ ρ : ℝ, cubeAt p U r ⊆ Metric.ball 0 ρ := by
  refine ⟨‖p‖ + (∑ _i : Fin d, r ^ 2 + 1), fun y hy => ?_⟩
  have hy' : ∀ i, |U.symm (y - p) i| < r := hy
  have h1 : ‖y - p‖ ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := by
    rw [← U.symm.norm_map (y - p), EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := abs_nonneg (U.symm (y - p) i)
    rw [← sq_abs]
    nlinarith [hy' i]
  have hc : (0 : ℝ) ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg r
  have h2 : ‖y - p‖ < ∑ _i : Fin d, r ^ 2 + 1 := by
    by_contra hcon
    have hcon' := not_lt.1 hcon
    have h3 : (∑ _i : Fin d, r ^ 2 + 1) * 1 ≤ ‖y - p‖ * ‖y - p‖ :=
      mul_le_mul hcon' (by linarith) zero_le_one (norm_nonneg _)
    rw [sq] at h1
    linarith
  rw [mem_ball_zero_iff]
  have h4 : ‖y‖ ≤ ‖p‖ + ‖y - p‖ := by
    have h5 := norm_add_le p (y - p)
    rwa [add_sub_cancel] at h5
  linarith

/-- Replacing the set `T` by `B` in a cube costs at most the volume of `T △ B` in a ball. -/
private theorem prof_volume_le (Q T B H : Set (E d)) {ρ : ℝ} (hQ : Q ⊆ Metric.ball 0 ρ) :
    volume.real (Q ∩ symmDiff T H)
      ≤ volume.real (Q ∩ symmDiff B H) + volume.real (symmDiff T B ∩ Metric.ball 0 ρ) := by
  have hsub : Q ∩ symmDiff T H ⊆ (Q ∩ symmDiff B H) ∪ (symmDiff T B ∩ Metric.ball 0 ρ) := by
    rintro x ⟨hxQ, hx⟩
    have hxb := hQ hxQ
    have hx' : x ∈ T ∧ x ∉ H ∨ x ∈ H ∧ x ∉ T := hx
    by_cases hxT : x ∈ T
    · by_cases hxB : x ∈ B
      · rcases hx' with h | h
        · exact Or.inl ⟨hxQ, Or.inl ⟨hxB, h.2⟩⟩
        · exact absurd hxT h.2
      · exact Or.inr ⟨Or.inl ⟨hxT, hxB⟩, hxb⟩
    · by_cases hxB : x ∈ B
      · exact Or.inr ⟨Or.inr ⟨hxB, hxT⟩, hxb⟩
      · rcases hx' with h | h
        · exact absurd h.1 hxT
        · exact Or.inl ⟨hxQ, Or.inr ⟨h.1, hxB⟩⟩
  have hub : (Q ∩ symmDiff B H) ∪ (symmDiff T B ∩ Metric.ball 0 ρ) ⊆ Metric.ball (0 : E d) ρ :=
    union_subset (inter_subset_left.trans hQ) inter_subset_right
  have hfin : volume ((Q ∩ symmDiff B H) ∪ (symmDiff T B ∩ Metric.ball 0 ρ)) ≠ ⊤ :=
    ((measure_mono hub).trans_lt measure_ball_lt_top).ne
  exact (measureReal_mono hsub hfin).trans (measureReal_union_le _ _)

/-! ### The measures -/

/-- The measure on `ℝ^d` with the density `c ∫ F(θ, ·) dP(θ)`, scaled by `R`. -/
private theorem prof_exists_measure (P : Measure ℝ) [IsFiniteMeasure P] {F : ℝ × E d → ℝ} (hF0 : ∀ q, 0 ≤ F q)
    (hFi : Integrable F (P.prod volume)) (R : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ ν : Measure (E d), IsFiniteMeasure ν ∧ ∀ B : Set (E d), MeasurableSet B →
      ν.real B = c * ∫ θ, (∫ x in dilate R B, F (θ, x)) ∂P := by
  have hg : Measurable fun q : ℝ × E d => R⁻¹ • q.2 := by
    first
      | exact measurable_snd.const_smul R⁻¹
      | fun_prop
  have hGi : Integrable (fun q => c * F q) (P.prod (volume : Measure (E d))) := hFi.const_mul c
  have hfin : IsFiniteMeasure ((P.prod (volume : Measure (E d))).withDensity
      fun q => ENNReal.ofReal (c * F q)) := isFiniteMeasure_withDensity_ofReal hGi.2
  refine ⟨((P.prod (volume : Measure (E d))).withDensity
      fun q => ENNReal.ofReal (c * F q)).map fun q => R⁻¹ • q.2,
    Measure.isFiniteMeasure_map _ _, fun B hB => ?_⟩
  have hpre : (fun q : ℝ × E d => R⁻¹ • q.2) ⁻¹' B = (univ : Set ℝ) ×ˢ dilate R B := by
    ext q
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  have hms : MeasurableSet ((univ : Set ℝ) ×ˢ dilate R B) := by
    rw [← hpre]
    exact hg hB
  have h0 : 0 ≤ᵐ[(P.prod (volume : Measure (E d))).restrict ((univ : Set ℝ) ×ˢ dilate R B)] fun q => c * F q :=
    Eventually.of_forall fun q => mul_nonneg hc (hF0 q)
  have h1 : ∫ q in (univ : Set ℝ) ×ˢ dilate R B, c * F q ∂(P.prod (volume : Measure (E d)))
      = ENNReal.toReal (∫⁻ q in (univ : Set ℝ) ×ˢ dilate R B, ENNReal.ofReal (c * F q)
          ∂(P.prod (volume : Measure (E d)))) :=
    integral_eq_lintegral_of_nonneg_ae h0 hGi.aestronglyMeasurable.restrict
  rw [map_measureReal_apply hg hB, hpre, measureReal_def, withDensity_apply _ hms, ← h1,
    integral_const_mul, setIntegral_prod F hFi.integrableOn, setIntegral_univ]

/-- A nearly optimal family for the open set `Ω`. -/
private theorem prof_exists_family {γ : ℝ} (hd : 1 ≤ d) (hγ : 1 ≤ γ) {Om : Set (E d)} (hOm : IsOpen Om)
    (hne : Om.Nonempty) (hvol : volume Om ≠ ⊤) :
    ∃ (N : ℕ) (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ), IsBessel Om v ∧ (∀ k, MeasurableSet (occ k)) ∧
      (∀ k, (occ k).Nonempty → energy (v k) ≤ mass (v k)) ∧
      ∫ θ, famExcess θ Om (occFam v occ θ) ∂(rieszMeasure γ) ≤ excess γ Om + γ := by
  have := isFiniteMeasure_rieszMeasure hγ
  obtain ⟨N, v, hmem, horth, hopt⟩ := exists_nearly_optimal hd hOm hne hvol 1 one_pos
  have hB : IsBessel Om v := isBessel_of_orthonormal hmem horth
  have hmass : ∀ k, mass (v k) = 1 := by
    intro k
    have h1 : ip (v k) (v k) = 1 := by
      rw [horth k k]
      exact indicator_of_mem (mem_singleton k) _
    have h2 : ip (v k) (v k) = ((mass (v k) : ℝ) : ℂ) := by
      unfold ip mass
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change (starRingEnd ℂ) (v k x) * v k x = ((‖v k x‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [h2] at h1
    exact_mod_cast h1
  have hocc : ∀ k, MeasurableSet (Ioc (energy (v k)) (1 : ℝ)) := fun k => measurableSet_Ioc
  refine ⟨N, v, fun k => Ioc (energy (v k)) 1, hB, hocc, ?_, ?_⟩
  · rintro k ⟨θ, hθ⟩
    rw [hmass k]
    exact hθ.1.le.trans hθ.2
  have hpt : ∀ θ ∈ Ioc (0 : ℝ) 1, famExcess θ Om (occFam v (fun k => Ioc (energy (v k)) 1) θ)
      ≤ (seaEnergy d θ * volume.real Om - rieszMean 1 Om θ) + 1 := by
    intro θ hθ
    have hsum : ∀ k, θ * mass (occFam v (fun k => Ioc (energy (v k)) 1) θ k)
        - energy (occFam v (fun k => Ioc (energy (v k)) 1) θ k) = max (θ - energy (v k)) 0 := by
      intro k
      by_cases hk : θ ∈ Ioc (energy (v k)) 1
      · have h1 : occFam v (fun k => Ioc (energy (v k)) 1) θ k = v k := by
          unfold occFam
          exact indicator_of_mem hk _
        rw [h1, hmass k, mul_one, max_eq_left (sub_nonneg.2 hk.1.le)]
      · have h1 : occFam v (fun k => Ioc (energy (v k)) 1) θ k = 0 := by
          unfold occFam
          exact indicator_of_notMem hk _
        have h2 : θ ≤ energy (v k) := by
          by_contra hcon
          exact hk ⟨not_le.1 hcon, hθ.2⟩
        have h3 : mass (0 : E d → ℂ) = 0 := by simp [mass]
        have h4 : energy (0 : E d → ℂ) = 0 := by simp [energy, gradSq, pd]
        rw [h1, h3, h4, max_eq_right (sub_nonpos.2 h2)]
        ring
    have h5 := hopt θ hθ.2
    unfold famExcess
    rw [Finset.sum_congr rfl fun k _ => hsum k]
    linarith
  have hex := excess_eq hd hγ hOm hne hvol
  have hint := (integrable_locDens_prod hγ hd hOm.measurableSet hvol hB hocc).2
  have hle : ∫ θ, famExcess θ Om (occFam v (fun k => Ioc (energy (v k)) 1) θ) ∂(rieszMeasure γ)
      ≤ ∫ θ, ((seaEnergy d θ * volume.real Om - rieszMean 1 Om θ) + 1) ∂(rieszMeasure γ) := by
    refine integral_mono_ae hint (hex.1.add (integrable_const 1)) ?_
    filter_upwards [rieszMeasure_ae γ] with θ hθ
    exact hpt θ hθ
  have hone : ∫ _θ, (1 : ℝ) ∂(rieszMeasure γ) = γ := by
    rw [integral_const, measureReal_def, rieszMeasure_univ hγ, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
      mul_one]
  rw [integral_add hex.1 (integrable_const 1), hone, ← hex.2] at hle
  exact hle

/-- The measure of the paper for one set, with its total mass and its values. -/
private theorem prof_exists_state {γ : ℝ} (hd : 1 ≤ d) (hγ : 1 ≤ γ) {Om : Set (E d)} (hOm : IsOpen Om)
    (hne : Om.Nonempty) (hvol : volume Om ≠ ⊤) {R : ℝ} (hR : 0 < R) :
    ∃ ν : Measure (E d), IsFiniteMeasure ν ∧ ν.real univ ≤ (R ^ (d - 1))⁻¹ * (excess γ Om + γ) ∧
      ∃ (N : ℕ) (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ), IsBessel Om v ∧ (∀ k, MeasurableSet (occ k)) ∧
        (∀ k, (occ k).Nonempty → energy (v k) ≤ mass (v k)) ∧
        ∫ θ, famExcess θ Om (occFam v occ θ) ∂(rieszMeasure γ) ≤ excess γ Om + γ ∧
        ∀ B : Set (E d), MeasurableSet B → ν.real B = (R ^ (d - 1))⁻¹ *
          ∫ θ, (∫ x in dilate R B, locDens θ Om (occFam v occ θ) x) ∂(rieszMeasure γ) := by
  have := isFiniteMeasure_rieszMeasure hγ
  obtain ⟨N, v, occ, hB, hocc, hem, hfam⟩ := prof_exists_family hd hγ hOm hne hvol
  have hc : 0 ≤ (R ^ (d - 1))⁻¹ := (inv_pos.2 (pow_pos hR _)).le
  obtain ⟨ν, hν, hval⟩ := prof_exists_measure (rieszMeasure γ)
    (F := fun q : ℝ × E d => locDens q.1 Om (occFam v occ q.1) q.2)
    (fun q => locDens_nonneg hOm.measurableSet hvol (isBessel_occFam hB occ q.1) q.1 q.2)
    (integrable_locDens_prod hγ hd hOm.measurableSet hvol hB hocc).1 R hc
  refine ⟨ν, hν, ?_, N, v, occ, hB, hocc, hem, hfam, hval⟩
  have hun : dilate R (univ : Set (E d)) = univ := by
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_univ (R⁻¹ • x)⟩
  have hin : ∀ θ, ∫ x in dilate R (univ : Set (E d)), locDens θ Om (occFam v occ θ) x
      = famExcess θ Om (occFam v occ θ) := by
    intro θ
    rw [hun, setIntegral_univ]
    exact (integral_locDens hd hOm.measurableSet hvol (isBessel_occFam hB occ θ) θ).2
  have hval' : ν.real univ = (R ^ (d - 1))⁻¹ *
      ∫ θ, famExcess θ Om (occFam v occ θ) ∂(rieszMeasure γ) := by
    rw [hval univ MeasurableSet.univ]
    congr 1
    exact integral_congr_ae (Eventually.of_forall hin)
  rw [hval']
  exact mul_le_mul_of_nonneg_left hfam hc

/-! ### The limit in the cubes and in the balls -/

private theorem prof_log_div {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => Real.log (R n) / R n) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hR

/-- If the balls `closedBall (y_k) ρ_k` are far from each other, their masses add up. -/
private theorem prof_sum_balls {K : ℕ} (ν : Measure (E d)) [IsFiniteMeasure ν] (z : Fin K → E d) (ρ : Fin K → ℝ)
    (h : ∀ k l, k ≠ l → ρ k + ρ l < ‖z k - z l‖) :
    ∑ k, ν.real {x | x - z k ∈ Metric.closedBall (0 : E d) (ρ k)} ≤ ν.real univ := by
  refine sum_measureReal_le_measureReal_univ (fun k _ => ?_) (fun k _ l _ hkl => ?_)
  · exact (measurable_id.sub_const (z k)) Metric.isClosed_closedBall.measurableSet
  · refine disjoint_left.2 fun x hxk hxl => ?_
    have h1 : ‖x - z k‖ ≤ ρ k := mem_closedBall_zero_iff.1 hxk
    have h2 : ‖x - z l‖ ≤ ρ l := mem_closedBall_zero_iff.1 hxl
    have h3 : ‖z k - z l‖ ≤ ‖x - z l‖ + ‖x - z k‖ := by
      have h4 := norm_sub_le (x - z l) (x - z k)
      have h5 : x - z l - (x - z k) = z k - z l := by abel
      rwa [h5] at h4
    linarith [h k l hkl]

/-- The bound (4.4) of the paper, in another form: let `E_n` be nonempty open sets of bounded volume and
`E_n - y_n^k → A_k` in `L¹_loc` for finitely many sequences `y_n^k` whose distances go to infinity. If the surface-scaled
excess is at most `M` for all `n`, then all perimeters are finite and `s_{γ,d} ∑ Per(A_k) ≤ M`. Assumed: De Giorgi's
structure theorem. -/
theorem profiles_core [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hRpos : ∀ n, 0 < R n) {En : ℕ → Set (E d)} (hopen : ∀ n, IsOpen (En n))
    (hne : ∀ n, (En n).Nonempty) {C₀ : ℝ} (hvol : ∀ n, volume (En n) ≤ ENNReal.ofReal C₀) {M : ℝ}
    (hM : ∀ n, excess γ (dilate (R n) (En n)) ≤ M * R n ^ (d - 1)) {K : ℕ} (y : Fin K → ℕ → E d)
    (hy : ∀ k l, k ≠ l → Tendsto (fun n => ‖y k n - y l n‖) atTop atTop) (A : Fin K → Set (E d))
    (hA : ∀ k, MeasurableSet (A k)) (hconv : ∀ k, TendstoL1loc (fun n => translate (En n) (-(y k n))) (A k)) :
    (∀ k, perimeter (A k) ≠ ⊤) ∧ surfaceConst γ d * ∑ k, (perimeter (A k)).toReal ≤ M := by
  have hd1 : 1 ≤ d := by omega
  have hEtop : ∀ n, volume (En n) ≠ ⊤ := fun n => ((hvol n).trans_lt ENNReal.ofReal_lt_top).ne
  have hOopen : ∀ n, IsOpen (dilate (R n) (En n)) := fun n => isOpen_dilate (hRpos n) (hopen n)
  have hOne : ∀ n, (dilate (R n) (En n)).Nonempty := by
    intro n
    obtain ⟨x, hx⟩ := hne n
    refine ⟨R n • x, ?_⟩
    change (R n)⁻¹ • (R n • x) ∈ En n
    rwa [inv_smul_smul₀ (hRpos n).ne']
  have hOtop : ∀ n, volume (dilate (R n) (En n)) ≠ ⊤ := by
    intro n
    rw [volume_dilate (hRpos n)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hEtop n)
  -- the perimeter is finite
  have hper : ∀ k, perimeter (A k) ≠ ⊤ := by
    intro k
    obtain ⟨c, hc, hcv⟩ := excess_ge_vExc (d := d) (γ := γ) hd1 hγ
    obtain ⟨C, hC, hP⟩ := perimeter_le_of_vExc (d := d) hd1
    have h := hP R (fun n => translate (En n) (-(y k n))) (A k) (c⁻¹ * M) hR
      (fun n => prof_measurable_translate (hopen n).measurableSet _)
      (fun n => by
        rw [volume_translate]
        exact hEtop n)
      (hA k) (hconv k) (Eventually.of_forall fun n => by
        rw [prof_dilate_translate (hRpos n), prof_vExc_translate]
        have h1 := (hcv _ (hOopen n) (hOne n) (hOtop n)).trans (hM n)
        have h2 : vExc (dilate (R n) (En n)) = c⁻¹ * (c * vExc (dilate (R n) (En n))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
        rw [h2, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (inv_pos.2 hc).le)
    exact (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hper, ?_⟩
  have hs : 0 < surfaceConst γ d := surfaceConst_pos hd hγ
  obtain ⟨C₁, hC₁, hcube⟩ := cube_average (d := d) (γ := γ) hd hγ
  -- the measures; for `R n < 1` take `0`
  have hstate : ∀ n, ∃ ν : Measure (E d), IsFiniteMeasure ν ∧ ν.real univ ≤ |M| + γ ∧ (1 ≤ R n →
      ν.real univ ≤ M + γ * (R n ^ (d - 1))⁻¹ ∧
      ∃ (N : ℕ) (v : Fin N → E d → ℂ) (occ : Fin N → Set ℝ), IsBessel (dilate (R n) (En n)) v ∧
        (∀ k, MeasurableSet (occ k)) ∧ (∀ k, (occ k).Nonempty → energy (v k) ≤ mass (v k)) ∧
        ∫ θ, famExcess θ (dilate (R n) (En n)) (occFam v occ θ) ∂(rieszMeasure γ)
          ≤ (|M| + γ) * R n ^ (d - 1) ∧
        ∀ B : Set (E d), MeasurableSet B → ν.real B = (R n ^ (d - 1))⁻¹ *
          ∫ θ, (∫ x in dilate (R n) B, locDens θ (dilate (R n) (En n)) (occFam v occ θ) x)
            ∂(rieszMeasure γ)) := by
    intro n
    have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
    by_cases h1 : 1 ≤ R n
    · obtain ⟨ν, hν, hun, N, v, occ, hB, hocc, hem, hfam, hval⟩ :=
        prof_exists_state hd1 hγ (hOopen n) (hOne n) (hOtop n) (hRpos n)
      have hP1 : 1 ≤ R n ^ (d - 1) := one_le_pow₀ h1
      have hP0 : 0 < R n ^ (d - 1) := zero_lt_one.trans_le hP1
      have hun2 : ν.real univ ≤ M + γ * (R n ^ (d - 1))⁻¹ := by
        refine hun.trans ?_
        have h2 : (R n ^ (d - 1))⁻¹ * (excess γ (dilate (R n) (En n)) + γ)
            ≤ (R n ^ (d - 1))⁻¹ * (M * R n ^ (d - 1) + γ) :=
          mul_le_mul_of_nonneg_left (by linarith [hM n]) (inv_pos.2 hP0).le
        have h3 : (R n ^ (d - 1))⁻¹ * (M * R n ^ (d - 1) + γ) = M + γ * (R n ^ (d - 1))⁻¹ := by
          have h4 : (R n ^ (d - 1))⁻¹ * R n ^ (d - 1) = 1 := inv_mul_cancel₀ hP0.ne'
          linear_combination M * h4
        linarith
      have hinv : (R n ^ (d - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
      refine ⟨ν, hν, ?_, fun _ => ⟨hun2, N, v, occ, hB, hocc, hem, ?_, hval⟩⟩
      · have h5 : γ * (R n ^ (d - 1))⁻¹ ≤ γ * 1 := mul_le_mul_of_nonneg_left hinv hγ0
        linarith [le_abs_self M]
      · have h6 : M * R n ^ (d - 1) ≤ |M| * R n ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self M) hP0.le
        have h7 : γ * 1 ≤ γ * R n ^ (d - 1) := mul_le_mul_of_nonneg_left hP1 hγ0
        have h8 : (|M| + γ) * R n ^ (d - 1) = |M| * R n ^ (d - 1) + γ * R n ^ (d - 1) := add_mul _ _ _
        linarith [hM n]
    · refine ⟨0, inferInstance, ?_, fun h => absurd h h1⟩
      rw [measureReal_zero_apply]
      exact add_nonneg (abs_nonneg M) hγ0
  choose ν hνfin hνm hνprop using hstate
  have hR1 : ∀ᶠ n in atTop, 1 ≤ R n := hR.eventually_ge_atTop 1
  have hshift : ∀ (k : Fin K) (n : ℕ), Measurable fun x : E d => x - y k n :=
    fun k n => measurable_id.sub_const (y k n)
  have hval : ∀ (k : Fin K) (n : ℕ) (B : Set (E d)), MeasurableSet B →
      ((ν n).map fun x => x - y k n).real B = (ν n).real {x | x - y k n ∈ B} := fun k n B hB =>
    map_measureReal_apply (hshift k n) hB
  -- the lower bound in the cubes
  have hcubes : ∀ k : Fin K, ∀ κ ∈ Ioc (0 : ℝ) (1 / 4), ∀ w : ℝ, 1 ≤ w → ∀ r ∈ Ioc (0 : ℝ) 1,
      ∀ (p : E d) (U : E d ≃ₗᵢ[ℝ] E d), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        surfaceConst γ d * (2 * (1 - 2 * κ) * r) ^ (d - 1) - C₁ * (1 / (w * κ) + κ) * r ^ (d - 1)
          - C₁ * w / (κ * r) * volume.real (cubeAt p U r ∩ symmDiff (A k) (halfAt p U)) - ε
        ≤ ((ν n).map fun x => x - y k n).real (closedCubeAt p U ((1 - κ / 2) * r)) := by
    intro k κ hκ w hw r hr p U ε hε
    obtain ⟨C₂, hC₂, hav⟩ := hcube κ hκ w hw r hr (max C₀ (|M| + γ))
    obtain ⟨ρ, hρ⟩ := prof_cube_subset_ball p U r
    have hδ : Tendsto (fun n => volume.real (symmDiff (translate (En n) (-(y k n))) (A k) ∩ Metric.ball 0 ρ))
        atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hconv k ρ)
      rw [ENNReal.toReal_zero] at h
      exact h
    have hδ' : Tendsto (fun n => C₁ * w / (κ * r) *
        volume.real (symmDiff (translate (En n) (-(y k n))) (A k) ∩ Metric.ball 0 ρ)) atTop (𝓝 0) := by
      have h := hδ.const_mul (C₁ * w / (κ * r))
      rwa [mul_zero] at h
    have hlog : Tendsto (fun n => C₂ * (Real.log (R n) / R n)) atTop (𝓝 0) := by
      have h := (prof_log_div hR).const_mul C₂
      rwa [mul_zero] at h
    have hc0 : 0 ≤ C₁ * w / (κ * r) :=
      div_nonneg (mul_nonneg hC₁.le (zero_le_one.trans hw)) (mul_nonneg hκ.1.le hr.1.le)
    filter_upwards [hR1, hR.eventually_ge_atTop C₂, hδ'.eventually_lt_const (half_pos hε),
      hlog.eventually_lt_const (half_pos hε)] with n hn1 hn2 hn3 hn4
    obtain ⟨-, N, v, occ, hB, hocc, hem, hfam, hνval⟩ := hνprop n hn1
    have hRd : 0 ≤ R n ^ d := pow_nonneg (hRpos n).le _
    have hRd1 : 0 ≤ R n ^ (d - 1) := pow_nonneg (hRpos n).le _
    have hC0' : (volume (En n)).toReal ≤ max C₀ (|M| + γ) := by
      have h1 : (volume (En n)).toReal ≤ (ENNReal.ofReal C₀).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol n)
      rw [ENNReal.toReal_ofReal'] at h1
      have h2 : 0 ≤ |M| + γ := add_nonneg (abs_nonneg M) (zero_le_one.trans hγ)
      exact h1.trans (max_le (le_max_left _ _) (h2.trans (le_max_right _ _)))
    have hv : volume.real (dilate (R n) (En n)) ≤ max C₀ (|M| + γ) * R n ^ d := by
      rw [measureReal_def, volume_dilate (hRpos n), ENNReal.toReal_mul, ENNReal.toReal_ofReal hRd, mul_comm]
      exact mul_le_mul_of_nonneg_right hC0' hRd
    have hf : ∫ θ, famExcess θ (dilate (R n) (En n)) (occFam v occ θ) ∂(rieszMeasure γ)
        ≤ max C₀ (|M| + γ) * R n ^ (d - 1) :=
      hfam.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hRd1)
    have key := hav (R n) hn2 (dilate (R n) (En n)) (hOopen n) (hOtop n) hv N v occ hB hocc hem hf
      (p + y k n) U
    rw [prof_dilate_inv (hRpos n), prof_cube_volume,
      ← hνval _ (prof_measurable_closedCubeAt (p + y k n) U ((1 - κ / 2) * r)),
      prof_closedCubeAt_add] at key
    rw [hval k n _ (prof_measurable_closedCubeAt p U ((1 - κ / 2) * r))]
    have hvle := mul_le_mul_of_nonneg_left
      (prof_volume_le (cubeAt p U r) (translate (En n) (-(y k n))) (A k) (halfAt p U) hρ) hc0
    rw [mul_add] at hvle
    linarith
  -- the balls
  have hballs : ∀ ε : ℝ, 0 < ε → ∀ k : Fin K, ∃ ρ : ℝ, ∀ᶠ n in atTop,
      surfaceConst γ d * (perimeter (A k)).toReal - ε
        ≤ (ν n).real {x | x - y k n ∈ Metric.closedBall (0 : E d) ρ} := by
    intro ε hε k
    obtain ⟨β, hβfin, hβu, hβ⟩ := hDG (A k) (hA k) (hper k)
    have := hβfin
    have hm : ∀ n, ((ν n).map fun x => x - y k n).real univ ≤ |M| + γ := by
      intro n
      rw [hval k n univ MeasurableSet.univ]
      exact hνm n
    have hfin' : ∀ n, IsFiniteMeasure ((ν n).map fun x => x - y k n) := by
      intro n
      have := hνfin n
      exact Measure.isFiniteMeasure_map _ _
    obtain ⟨ρ, hρ⟩ := lower_of_cubes hd (hA k) hβ hs.le hC₁.le (fun n => (ν n).map fun x => x - y k n) hfin' hm
      (hcubes k) ε hε
    refine ⟨ρ, ?_⟩
    filter_upwards [hρ] with n hn
    have hβr : β.real univ = (perimeter (A k)).toReal := by rw [measureReal_def, hβu]
    rw [hβr] at hn
    rw [← hval k n _ Metric.isClosed_closedBall.measurableSet]
    exact hn
  -- the sum over the balls and the limit
  have hsum : ∀ ε : ℝ, 0 < ε →
      ∑ k : Fin K, (surfaceConst γ d * (perimeter (A k)).toReal - ε) ≤ M := by
    intro ε hε
    choose ρ hρ using hballs ε hε
    have h1 : ∀ᶠ n in atTop, ∀ k : Fin K, surfaceConst γ d * (perimeter (A k)).toReal - ε
        ≤ (ν n).real {x | x - y k n ∈ Metric.closedBall (0 : E d) (ρ k)} := eventually_all.2 hρ
    have h2 : ∀ᶠ n in atTop, ∀ k l : Fin K, k ≠ l → ρ k + ρ l < ‖y k n - y l n‖ := by
      refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
      by_cases hkl : k = l
      · exact Eventually.of_forall fun n h => absurd hkl h
      · filter_upwards [(hy k l hkl).eventually_gt_atTop (ρ k + ρ l)] with n hn _
        exact hn
    have hlim : Tendsto (fun n => M + γ * (R n ^ (d - 1))⁻¹) atTop (𝓝 M) := by
      have h3 : Tendsto (fun n => (R n ^ (d - 1))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : d - 1 ≠ 0)).comp hR)
      have h4 := (h3.const_mul γ).const_add M
      rwa [mul_zero, add_zero] at h4
    refine ge_of_tendsto hlim ?_
    filter_upwards [hR1, h1, h2] with n hn1 hn2 hn3
    have := hνfin n
    calc ∑ k : Fin K, (surfaceConst γ d * (perimeter (A k)).toReal - ε)
        ≤ ∑ k : Fin K, (ν n).real {x | x - y k n ∈ Metric.closedBall (0 : E d) (ρ k)} :=
          Finset.sum_le_sum fun k _ => hn2 k
      _ ≤ (ν n).real univ := prof_sum_balls (ν n) (fun k => y k n) ρ hn3
      _ ≤ M + γ * (R n ^ (d - 1))⁻¹ := (hνprop n hn1).1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have h := hsum (ε / ((K : ℝ) + 1)) (div_pos hε hK)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have h9 : (K : ℝ) * (ε / ((K : ℝ) + 1)) ≤ ε := by
    have h10 : ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) = ε := mul_div_cancel₀ ε hK.ne'
    have h11 : 0 < ε / ((K : ℝ) + 1) := div_pos hε hK
    linarith [add_mul (K : ℝ) 1 (ε / ((K : ℝ) + 1))]
  linarith

end OptimalBalls

end
