-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Paper
public import OptimalBalls.Admissible

/-! # The lemmas and the proposition of the paper with their numbers -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

local notation:max "B1" => Metric.closedBall (0 : E d) 1
local notation:max "cx" f:max => fun x => ((f x : ℝ) : ℂ)
local notation:max "iD" => iteratedFDeriv ℝ
local notation:max "vr" => Measure.real volume
local notation:max "oR" => ENNReal.ofReal
local notation:max "li" => (by linarith)
private lemma ml {a b c : ℝ} (h : b ≤ c) (k : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h k
private lemma mr {a b c : ℝ} (h : b ≤ c) (k : 0 ≤ a) : b * a ≤ c * a := mul_le_mul_of_nonneg_right h k
private lemma mn {a b : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a * b := mul_nonneg h k
private lemma pn {a : ℝ} (h : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n := pow_nonneg h n
private lemma m0 {A : Set (E d)} : 0 ≤ volume.real A := measureReal_nonneg

/-! ### Lemma 2.2 -/
private lemma one_add_pow_le (n:ℕ) {t:ℝ} (ht:0 ≤ t):(1+t)^n ≤2^n*(1+t^n):=by
 have h2:(0:ℝ)< 2^n:=by positivity
 have h3:0 ≤ t^n:=pn ht n
 rcases le_total t 1 with h | h
 ·calc (1+t)^n ≤2^n:=pow_le_pow_left₀ li li n
   _ ≤2^n*(1+t^n):=by nlinarith [mn h2.le h3]
 ·calc (1+t)^n ≤(2*t)^n:=pow_le_pow_left₀ li li n
   _ = 2^n*t^n:=mul_pow _ _ _
   _ ≤2^n*(1+t^n):=by nlinarith
private lemma cpt {f:E d → ℝ} (hs:tsupport f⊆Metric.ball 0 1):HasCompactSupport f:=
 (isCompact_closedBall (0:E d) 1).of_isClosed_subset (isClosed_tsupport f)
  (hs.trans Metric.ball_subset_closedBall)
open scoped FourierTransform in
private lemma decay_aux {f:E d → ℝ} (hf:ContDiff ℝ ∞ f) (hs:tsupport f⊆Metric.ball 0 1) {B:ℕ → ℝ}
  (hB:∀j x,‖iD j f x‖ ≤ B j) (m:ℕ) (q:E d) :
  ‖q‖^m*‖𝓕 (cx f) q‖
   ≤ 2^m*∑j ∈ Finset.range (m+1),|B j| *vr (B1):=by
 have hg:ContDiff ℝ ∞ (cx f):=Complex.ofRealCLM.contDiff.comp hf
 have hc:=cpt hs
 have hj:∀j:ℕ,(j:ℕ∞ω) ≤((⊤:ℕ∞):ℕ∞ω):=fun j=>mod_cast le_top
 have hnorm:∀(j:ℕ) (x:E d),‖iD j (cx f) x‖ = ‖iD j f x‖:=
  fun j x=>LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI hf.contDiffAt (hj j)
 have hint:∀k j:ℕ,Integrable (fun v:E d=>‖v‖^k*‖iD j (cx f) v‖):=by
  intro k j
  simp only [hnorm]
  refine ((continuous_norm.pow k).mul (hf.continuous_iteratedFDeriv (hj j)).norm).integrable_of_hasCompactSupport (HasCompactSupport.intro hc fun x hx=>?_)
  change ‖x‖^k*‖iD j f x‖ = 0
  rw[image_eq_zero_of_notMem_tsupport fun h=>hx (tsupport_iteratedFDeriv_subset j h),norm_zero,mul_zero]
 have hle:∀j:ℕ,∫ v:E d,‖v‖^0*‖iD j (cx f) v‖
   ≤ |B j| *vr (B1):=by
  intro j
  have h0:∀x:E d,x ∉ B1 →
    ‖x‖^0*‖iD j (cx f) x‖ = 0:=by
   intro x hx
   rw[hnorm,image_eq_zero_of_notMem_tsupport fun h =>
    hx (Metric.ball_subset_closedBall (hs (tsupport_iteratedFDeriv_subset j h))),norm_zero,mul_zero]
  rw[←setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
   fun x _=>?_)
  rw[pow_zero,one_mul,norm_norm,hnorm]
  exact (hB j x).trans (le_abs_self _)
 have main:=Real.pow_mul_norm_iteratedFDeriv_fourier_le (K:=0) (N:=⊤) (f:=cx f) hg
  (fun k j _ _=>hint k j) (k:=0) (n:=m) (by simp) le_top q
 rw[norm_iteratedFDeriv_zero] at main
 refine main.trans ?_
 have e:(2*Real.pi)^0*(2*((0:ℕ):ℝ)+2)^m = 2^m:=by norm_num
 rw[e]
 refine ml ?_ (by positivity)
 rw[Finset.sum_product]
 simp only [zero_add,Finset.range_one,Finset.sum_singleton]
 exact Finset.sum_le_sum fun j _=>hle j
open scoped FourierTransform in
private lemma decay (n:ℕ) (Fs:Set (E d → ℝ)) (hsmooth:∀f ∈ Fs,ContDiff ℝ ∞ f)
  (hsupp:∀f ∈ Fs,tsupport f⊆Metric.ball 0 1)
  (hbdd:∀k:ℕ,∃B:ℝ,∀f ∈ Fs,∀x,‖iD k f x‖ ≤ B) :
  ∃A:ℝ,0 ≤ A ∧ ∀f ∈ Fs,∀q,‖𝓕 (cx f) q‖ ≤ A*((1+‖q‖)^n)⁻¹:=by
 choose B hB using hbdd
 obtain ⟨L,hL⟩:∃L:ℕ → ℝ,∀m,L m = 2^m*∑j ∈ Finset.range (m+1),
  |B j| *vr (B1):=⟨_,fun _=>rfl⟩
 have hL0:∀m,0 ≤ L m:=fun m=>by
  rw[hL]
  exact mn (by positivity) (Finset.sum_nonneg fun j _=>mn (abs_nonneg _) m0)
 refine ⟨2^n*(L 0+L n),mn (by positivity) (add_nonneg (hL0 0) (hL0 n)),fun f hf q=>?_⟩
 have h0:=decay_aux (hsmooth f hf) (hsupp f hf) (fun j x=>hB j f hf x) 0 q
 have h1:=decay_aux (hsmooth f hf) (hsupp f hf) (fun j x=>hB j f hf x) n q
 rw[←hL] at h0 h1
 rw[pow_zero,one_mul] at h0
 have h2:(0:ℝ)< (1+‖q‖)^n:=by positivity
 rw[←div_eq_mul_inv,le_div_iff₀ h2]
 calc ‖𝓕 (cx f) q‖*(1+‖q‖)^n
   ≤ ‖𝓕 (cx f) q‖*(2^n*(1+‖q‖^n)):=
    ml (one_add_pow_le n (norm_nonneg q)) (norm_nonneg _)
  _ = 2^n*(‖𝓕 (cx f) q‖+‖q‖^n*‖𝓕 (cx f) q‖):=by ring
  _ ≤2^n*(L 0+L n):=ml (add_le_add h0 h1) (by positivity)
/-- **Lemma 2.2** of the paper for operators of finite rank `Γ = ∑_l |G_l⟩⟨G_l|`, `0 ≤ Γ ≤ 1`, with test functions
`G_l` in `Ω`. The set `𝓕` is bounded in `C_c^∞(B_1(0))`: all derivatives are bounded uniformly. -/
theorem lemma_2_2 (hd : 2 ≤ d) (C₀ : ℝ) (𝓕s : Set (E d → ℝ)) (hsmooth : ∀ f ∈ 𝓕s, ContDiff ℝ ∞ f)
    (hsupp : ∀ f ∈ 𝓕s, tsupport f ⊆ Metric.ball 0 1)
    (hbdd : ∀ k : ℕ, ∃ B : ℝ, ∀ f ∈ 𝓕s, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ B) :
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ Ω : Set (E d), IsOpen Ω → volume Ω ≠ ⊤ →
      volume.real Ω ≤ C₀ * R ^ d → ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G →
      ∑ l, (mass (G l) + energy (G l)) ≤ C₀ * R ^ d → ∀ f ∈ 𝓕s,
      |(∫ x, f (R⁻¹ • x) * locDens θ Ω G x) - localEnergy θ Ω G (fun x => f (R⁻¹ • x))|
        ≤ C * (R ^ ((d : ℝ) - 2) * Real.log R) := by
 obtain ⟨C,hC,hloc⟩:=local_scaled (d:=d) hd
 obtain ⟨A,hA,hdec⟩:=decay (d+5) 𝓕s hsmooth hsupp hbdd
 refine ⟨C*A*(2*C₀),?_⟩
 intro R hR θ hθ Ω hΩ hvol hv ι _ G hG hs f hf
 have hR0:(0:ℝ)< R:=by linarith
 have hlog:0 ≤ Real.log R:=Real.log_nonneg li
 have hmem:(cx f) ∈ testFunctions (univ:Set (E d)):=by
  change ContDiff ℝ ∞ (cx f) ∧ HasCompactSupport (cx f) ∧
   tsupport (cx f)⊆univ
  exact ⟨Complex.ofRealCLM.contDiff.comp (hsmooth f hf),
   (cpt (hsupp f hf)).comp_left (g:=fun t:ℝ=>(t:ℂ)) Complex.ofReal_zero,subset_univ _⟩
 have e1:∀q:E d,(1+‖q‖)^(-((d:ℝ)+5))= ((1+‖q‖)^(d+5))⁻¹:=fun q=>by
  rw[Real.rpow_neg (by positivity),show ((d:ℝ)+5)= ((d+5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
 have main:=hloc θ hθ Ω hΩ.measurableSet hvol ι G hG f A hmem
  (fun q=>by rw[e1]; exact hdec f hf q) R hR
 refine main.trans ?_
 have hsz:size Ω G ≤2*C₀*R^d:=by
  unfold size
  linarith
 have e:R^((d:ℝ)-2)= R^d*R^(-(2:ℝ)):=by
  rw[sub_eq_add_neg,Real.rpow_add hR0,Real.rpow_natCast]
 have hr:0 ≤ R^(-(2:ℝ)):=Real.rpow_nonneg hR0.le _
 calc C*A*size Ω G*(R^(-(2:ℝ))*Real.log R)
   ≤ C*A*(2*C₀*R^d)*(R^(-(2:ℝ))*Real.log R):=
    mr (ml hsz (mn hC.le hA)) (mn hr hlog)
  _ = C*A*(2*C₀)*(R^((d:ℝ)-2)*Real.log R):=by rw[e]; ring

/-! ### Cubes and the perimeter -/
private lemma le_perimeter (A:Set (E d)) {φ:E d → E d} (h1:ContDiff ℝ 1 φ) (h2:HasCompactSupport φ)
  (h3:∀x,‖φ x‖ ≤1):oR (∫ x in A,divergence φ x)≤ perimeter A:=
 le_iSup (fun φ:{φ:E d → E d // ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀x,‖φ x‖ ≤1} =>
  oR (∫ x in A,divergence φ.1 x)) ⟨φ,h1,h2,h3⟩
private lemma cubeAt_subset (hd:1 ≤ d) {S:ℝ} (hS:0 ≤ S) (x:E d) (U:E d ≃ₗᵢ[ℝ] E d) :
  cubeAt x U S⊆Metric.closedBall x (d*S):=by
 intro z hz
 rw[mem_closedBall_iff_norm,←U.symm.norm_map]
 obtain ⟨y,hy⟩:∃y,y = U.symm (z-x):=⟨_,rfl⟩
 have hy':∀i,|y i| < S:=by rw[hy]; exact hz
 rw[←hy]
 refine le_of_sq_le_sq ?_ (mn (Nat.cast_nonneg d) hS)
 rw[EuclideanSpace.real_norm_sq_eq]
 have h1:(1:ℝ)≤ d:=by exact_mod_cast hd
 calc ∑i,y i^2 ≤ ∑_i:Fin d,S^2:=
    Finset.sum_le_sum fun i _=>sq_le_sq' (abs_lt.1 (hy' i)).1.le (abs_lt.1 (hy' i)).2.le
  _ = d*S^2:=by simp
  _ ≤(d*S)^2:=by
    nlinarith [mn (mn (zero_le_one.trans h1) (sub_nonneg.2 h1)) (sq_nonneg S)]
/-- The product cut-off `∏_j χ(y_j)`. -/
private def cw (χ:ℝ → ℝ) (y:E d) : ℝ := ∏j,χ (y j)
private lemma cw_smooth {χ:ℝ → ℝ} (h:ContDiff ℝ 1 χ) : ContDiff ℝ 1 (cw χ : E d → ℝ):=by
 unfold cw
 exact contDiff_prod fun j _=>h.comp ((EuclideanSpace.proj j : E d →L[ℝ] ℝ).contDiff)
private lemma cw_zero {χ:ℝ → ℝ} {s:ℝ} (h0:∀t,s < |t| → χ t = 0) {S:ℝ} (hs:s < S) {y:E d} (hy:y ∉ cube d S) :
  fderiv ℝ (cw χ) y = 0:=by
 refine fderiv_of_notMem_tsupport ℝ fun h=>hy ?_
 have hc:IsClosed {y:E d | ∀i,|y i| ≤ s}:=by
  have e:{y:E d | ∀i,|y i| ≤ s} = ⋂i,{y:E d | |y i| ≤ s}:=by ext y; simp
  rw[e]
  exact isClosed_iInter fun i=>isClosed_le (EuclideanSpace.proj i : E d →L[ℝ] ℝ).continuous.abs continuous_const
 have hsub:Function.support (cw χ : E d → ℝ)⊆{y:E d | ∀i,|y i| ≤ s}:=by
  intro z hz i
  by_contra hi
  exact hz (Finset.prod_eq_zero (Finset.mem_univ i) (h0 _ (not_le.1 hi)))
 have h1:y ∈ {y:E d | ∀i,|y i| ≤ s}:=closure_minimal hsub hc h
 exact fun i=>(h1 i).trans_lt hs
private lemma cw_pd [NeZero d] {χ:ℝ → ℝ} (h:ContDiff ℝ 1 χ) (y:E d) :
  fderiv ℝ (cw χ) y (EuclideanSpace.single 0 1) = deriv χ (y 0)*∏j ∈ Finset.univ.erase 0,χ (y j):=by
 have h1:DifferentiableAt ℝ (cw χ) y:=(cw_smooth h).differentiable one_ne_zero y
 rw[←h1.lineDeriv_eq_fderiv]
 refine HasLineDerivAt.lineDeriv ?_
 have e:(fun t:ℝ=>cw χ (y+t • EuclideanSpace.single (0:Fin d) (1:ℝ))) =
   fun t=>χ (y 0+t)*∏j ∈ Finset.univ.erase 0,χ (y j):=by
  funext t
  unfold cw
  rw[←Finset.mul_prod_erase _ _ (Finset.mem_univ (0:Fin d))]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj=>?_
    simp [Finset.ne_of_mem_erase hj]
 change HasDerivAt (fun t:ℝ=>cw χ (y+t • EuclideanSpace.single (0:Fin d) (1:ℝ))) _ 0
 rw[e]
 refine HasDerivAt.mul_const ?_ _
 have h2:HasDerivAt χ (deriv χ (y 0)) (y 0+0):=by
  rw[add_zero]
  exact (h.differentiable one_ne_zero _).hasDerivAt
 exact h2.comp_const_add (y 0) 0
/-- The integral of the derivative over the half space. -/
private lemma cw_half [NeZero d] {χ:ℝ → ℝ} (h:ContDiff ℝ 1 χ) (hc:HasCompactSupport χ) :
  ∫ y in halfSpace d,fderiv ℝ (cw χ) y (EuclideanSpace.single 0 1) = χ 0*(∫ t,χ t)^(d-1):=by
 have hm:MeasurableSet (halfSpace d):=
  (isOpen_lt (EuclideanSpace.proj 0 : E d →L[ℝ] ℝ).continuous continuous_const).measurableSet
 let f:Fin d → ℝ → ℝ:=fun j=>if j = 0 then (Iio 0).indicator (deriv χ) else χ
 have e:(halfSpace d).indicator (fun y=>fderiv ℝ (cw χ) y (EuclideanSpace.single 0 1)) =
   fun y:E d=>(fun z:Fin d → ℝ=>∏j,f j (z j)) (WithLp.ofLp y):=by
  funext y
  have e1:∏j,f j (y j) = (Iio 0).indicator (deriv χ) (y 0)*∏j ∈ Finset.univ.erase 0,χ (y j):=by
   rw[←Finset.mul_prod_erase _ _ (Finset.mem_univ (0:Fin d))]
   refine congrArg₂ (·*·) (by simp [f]) (Finset.prod_congr rfl fun j hj=>?_)
   simp [f,Finset.ne_of_mem_erase hj]
  change _ = ∏j,f j (y j)
  rw[e1]
  by_cases hy:y 0 < 0
  · rw[indicator_of_mem (show y ∈ halfSpace d from hy),indicator_of_mem (show y 0 ∈ Iio (0:ℝ) from hy),cw_pd h]
  · rw[indicator_of_notMem (show y ∉ halfSpace d from hy),indicator_of_notMem (show y 0 ∉ Iio (0:ℝ) from hy),zero_mul]
 have hmp:MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume:=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
 have h2:=hmp.integral_comp' (fun z:Fin d → ℝ=>∏j,f j (z j))
 rw[←integral_indicator hm,e]
 refine h2.trans ?_
 rw[integral_fintype_prod_volume_eq_prod,←Finset.mul_prod_erase _ _ (Finset.mem_univ (0:Fin d))]
 congr 1
 · simp only [f,ite_true]
   rw[integral_indicator measurableSet_Iio,←integral_Iic_eq_integral_Iio]
   exact hc.integral_Iic_deriv_eq h 0
 · rw[Finset.prod_congr rfl (g:=fun _=>∫ t,χ t) fun j hj=>by simp [f,Finset.ne_of_mem_erase hj]]
   simp
/-- The rigid motion of a cube. -/
private lemma rg_fderiv {g:E d → ℝ} (hg:ContDiff ℝ 1 g) (p:E d) (U:E d ≃ₗᵢ[ℝ] E d) (x v:E d) :
  fderiv ℝ (fun x=>g (U.symm (x-p))) x v = fderiv ℝ g (U.symm (x-p)) (U.symm v):=by
 have h1:HasFDerivAt (fun x:E d=>U.symm (x-p)) U.symm.toContinuousLinearEquiv.toContinuousLinearMap x:=
  U.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
 have h2:=(hg.differentiable one_ne_zero (U.symm (x-p))).hasFDerivAt.comp x h1
 have h3:fderiv ℝ (fun x=>g (U.symm (x-p))) x = _:=h2.fderiv
 rw[h3]
 rfl
private lemma rg_smooth {g:E d → ℝ} (hg:ContDiff ℝ 1 g) (p:E d) (U:E d ≃ₗᵢ[ℝ] E d) :
  ContDiff ℝ 1 (fun x=>g (U.symm (x-p))):=
 hg.comp (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))
private lemma rg_int (p:E d) (U:E d ≃ₗᵢ[ℝ] E d) (f:E d → ℝ) : ∫ x,f (U.symm (x-p)) = ∫ y,f y:=by
 have h1:=integral_sub_right_eq_self (μ:=volume) (fun x=>f (U.symm x)) p
 rw[h1]
 exact U.symm.measurePreserving.integral_comp U.symm.toHomeomorph.measurableEmbedding f
private lemma div_sum {n:ℕ} {g:Fin n → E d → ℝ} (hg:∀i,ContDiff ℝ 1 (g i)) (v:Fin n → E d) (x:E d) :
  divergence (fun x=>∑i,g i x • v i) x = ∑i,fderiv ℝ (g i) x (v i):=by
 have h1:HasFDerivAt (fun x=>∑i,g i x • v i) (∑i,(fderiv ℝ (g i) x).smulRight (v i)) x:=
  HasFDerivAt.fun_sum fun i _=>((hg i).differentiable one_ne_zero x).hasFDerivAt.smul_const (v i)
 unfold divergence pd
 rw[h1.fderiv]
 have h2:∀k:Fin d,((∑i,(fderiv ℝ (g i) x).smulRight (v i)) (EuclideanSpace.single k (1:ℝ))) k =
   ∑i,fderiv ℝ (g i) x (EuclideanSpace.single k 1)*v i k:=by
  intro k
  simp
 simp only [h2]
 rw[Finset.sum_comm]
 refine Finset.sum_congr rfl fun i _=>?_
 have h3:v i = ∑k,v i k • EuclideanSpace.single k (1:ℝ):=by
  ext j
  simp [Finset.sum_apply,Pi.single_apply]
 conv_rhs=>rw[h3,map_sum]
 exact Finset.sum_congr rfl fun k _=>by rw[map_smul,smul_eq_mul,mul_comm]
private lemma cut_exists {S r:ℝ} (hr:0 < r) (hrS:r < S) : ∃χ:ℝ → ℝ,∃s:ℝ,s < S ∧ ContDiff ℝ 1 χ ∧
  HasCompactSupport χ ∧ (∀t,0 ≤ χ t) ∧ (∀t,χ t ≤ 1) ∧ (∀t,s < |t| → χ t = 0) ∧ χ 0 = 1 ∧ 2*r ≤ ∫ t,χ t:=by
 let b:ContDiffBump (0:ℝ):=⟨r,(r+S)/2,hr,by linarith⟩
 refine ⟨b,(r+S)/2,by linarith,b.contDiff,b.hasCompactSupport,fun t=>b.nonneg,fun t=>b.le_one,fun t ht=>?_,?_,?_⟩
 · refine b.zero_of_le_dist ?_
   rw[Real.dist_0_eq_abs]
   exact ht.le
 · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self hr.le)
 · have h1:∫ t,(Icc (-r) r).indicator (fun _=>(1:ℝ)) t = 2*r:=by
    rw[integral_indicator measurableSet_Icc]
    simp only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ,Real.volume_real_Icc]
    rw[max_eq_left (by linarith)]
    ring
   rw[←h1]
   refine integral_mono ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp)))
    (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport) fun t=>?_
   by_cases ht:t ∈ Icc (-r) r
   · rw[indicator_of_mem ht]
     refine (b.one_of_mem_closedBall ?_).ge
     rw[Metric.mem_closedBall,Real.dist_0_eq_abs]
     exact abs_le.2 ht
   · rw[indicator_of_notMem ht]
     exact b.nonneg
/-- The bound for one cut-off function. -/
private lemma cubes_aux [NeZero d] (hd:2 ≤ d) {S r:ℝ} (hr:0 < r) (hrS:r < S) {n:ℕ} (p:Fin n → E d)
  (U:Fin n → E d ≃ₗᵢ[ℝ] E d) {P:Set (E d)} (hP:MeasurableSet P)
  (hdisj:Pairwise (fun i j=>Disjoint (cubeAt (p i) (U i) S) (cubeAt (p j) (U j) S)))
  (hflat:∀i,∀x ∈ cubeAt (p i) (U i) S,(x ∈ P ↔ x ∈ halfAt (p i) (U i))) :
  oR (n*(2*r)^(d-1))≤ perimeter P:=by
 obtain ⟨χ,s,hsS,hχ,hχc,h0,h1,hs,hχ0,hint⟩:=cut_exists hr hrS
 have hS:0 ≤ S:=(hr.trans hrS).le
 have hw:ContDiff ℝ 1 (cw χ : E d → ℝ):=cw_smooth hχ
 have hw0:∀{y:E d},y ∉ cube d S → cw χ y = 0:=by
  intro y hy
  obtain ⟨i,hi⟩:∃i,S ≤ |y i|:=by
   by_contra hh
   exact hy fun i=>not_le.1 fun h=>hh ⟨i,h⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hs _ (hsS.trans_le hi))
 have hw1:∀y:E d,|cw χ y| ≤ 1:=by
  intro y
  unfold cw
  rw[abs_of_nonneg (Finset.prod_nonneg fun i _=>h0 _)]
  exact Finset.prod_le_one₀ (fun i _=>h0 _) fun i _=>h1 _
 let g:Fin n → E d → ℝ:=fun i x=>cw χ ((U i).symm (x-p i))
 have hg:∀i,ContDiff ℝ 1 (g i):=fun i=>rg_smooth hw (p i) (U i)
 have hg0:∀i x,x ∉ cubeAt (p i) (U i) S → g i x = 0:=fun i x hx=>hw0 hx
 let e0:E d:=EuclideanSpace.single 0 1
 let φ:E d → E d:=fun x=>∑i,g i x • U i e0
 have hφ:ContDiff ℝ 1 φ:=ContDiff.sum fun i _=>(hg i).smul contDiff_const
 have hgc:∀i,HasCompactSupport (g i):=fun i=>
  HasCompactSupport.intro (isCompact_closedBall (p i) (d*S)) fun x hx=>
   hg0 i x fun h=>hx (cubeAt_subset (by lia) hS (p i) (U i) h)
 have hφc:HasCompactSupport φ:=by
  refine HasCompactSupport.intro (isCompact_iUnion fun i=>isCompact_closedBall (p i) (d*S)) fun x hx=>?_
  refine Finset.sum_eq_zero fun i _=>?_
  rw[hg0 i x fun h=>hx (mem_iUnion.2 ⟨i,cubeAt_subset (by lia) hS (p i) (U i) h⟩),zero_smul]
 have hφ1:∀x,‖φ x‖ ≤ 1:=by
  intro x
  by_cases hx:∃i,x ∈ cubeAt (p i) (U i) S
  · obtain ⟨i,hi⟩:=hx
    have e:φ x = g i x • U i e0:=by
     refine Finset.sum_eq_single i (fun j _ hj=>?_) fun h=>absurd (Finset.mem_univ i) h
     rw[hg0 j x fun h=>(Set.disjoint_left.1 (hdisj hj) h) hi,zero_smul]
    rw[e,norm_smul,(U i).norm_map,Real.norm_eq_abs]
    simpa [e0] using hw1 _
  · have e:φ x = 0:=Finset.sum_eq_zero fun i _=>by rw[hg0 i x fun h=>hx ⟨i,h⟩,zero_smul]
    rw[e,norm_zero]
    exact zero_le_one
 have hdiv:∀x,divergence φ x = ∑i,fderiv ℝ (g i) x (U i e0):=div_sum hg fun i=>U i e0
 have hterm:∀i,∫ x in P,fderiv ℝ (g i) x (U i e0) = χ 0*(∫ t,χ t)^(d-1):=by
  intro i
  rw[←cw_half (d:=d) hχ hχc]
  have hm:MeasurableSet (halfSpace d):=
   (isOpen_lt (EuclideanSpace.proj 0 : E d →L[ℝ] ℝ).continuous continuous_const).measurableSet
  rw[←integral_indicator hP,←integral_indicator hm]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x=>?_)) (rg_int (p i) (U i) _)
  have hd1:fderiv ℝ (g i) x (U i e0) = fderiv ℝ (cw χ) ((U i).symm (x-p i)) e0:=by
   rw[rg_fderiv hw (p i) (U i) x (U i e0),(U i).symm_apply_apply]
  by_cases hx:x ∈ cubeAt (p i) (U i) S
  · by_cases hxP:x ∈ P
    · have h2:(U i).symm (x-p i) ∈ halfSpace d:=(hflat i x hx).1 hxP
      simp only [indicator_of_mem hxP,indicator_of_mem h2]
      exact hd1
    · have h2:(U i).symm (x-p i) ∉ halfSpace d:=fun h=>hxP ((hflat i x hx).2 h)
      simp only [indicator_of_notMem hxP,indicator_of_notMem h2]
  · have h3:fderiv ℝ (cw χ) ((U i).symm (x-p i)) = 0:=cw_zero hs hsS hx
    have h4:fderiv ℝ (g i) x (U i e0) = 0:=by rw[hd1,h3]; rfl
    have h5:fderiv ℝ (cw χ) ((U i).symm (x-p i)) (EuclideanSpace.single 0 1) = 0:=by rw[h3]; rfl
    have h6:P.indicator (fun x=>fderiv ℝ (g i) x (U i e0)) x = 0:=indicator_apply_eq_zero.2 fun _=>h4
    have h7:(halfSpace d).indicator (fun y=>fderiv ℝ (cw χ) y (EuclideanSpace.single 0 1))
      ((U i).symm (x-p i)) = 0:=indicator_apply_eq_zero.2 fun _=>h5
    exact h6.trans h7.symm
 have hI:∫ x in P,divergence φ x = n*(∫ t,χ t)^(d-1):=by
  simp only [hdiv]
  rw[integral_finsetSum _ fun i _=>?_]
  · simp only [hterm,hχ0,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  · refine Integrable.integrableOn ?_
    exact (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
     ((hgc i).fderiv_apply ℝ _)
 refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_perimeter P hφ hφc hφ1)
 rw[hI]
 exact ml (pow_le_pow_left₀ (by linarith) hint _) (Nat.cast_nonneg n)
/-- The cubes along the faces of a set `P` with flat boundary pieces: their total cross section is at most the
perimeter. -/
theorem cubes_le_perimeter [NeZero d] (hd : 2 ≤ d) {S : ℝ} (hS : 0 < S) {n : ℕ} (p : Fin n → E d)
    (U : Fin n → E d ≃ₗᵢ[ℝ] E d) {P : Set (E d)} (hP : MeasurableSet P)
    (hdisj : Pairwise (fun i j => Disjoint (cubeAt (p i) (U i) S) (cubeAt (p j) (U j) S)))
    (hflat : ∀ i, ∀ x ∈ cubeAt (p i) (U i) S, (x ∈ P ↔ x ∈ halfAt (p i) (U i))) :
    ENNReal.ofReal (n * (2 * S) ^ (d - 1)) ≤ perimeter P := by
 have hc:Continuous fun r:ℝ=>oR (n*(2*r)^(d-1)):=
  ENNReal.continuous_ofReal.comp (continuous_const.mul ((continuous_const.mul continuous_id).pow _))
 refine le_of_tendsto ((hc.tendsto S).mono_left (nhdsWithin_le_nhds (s:=Iio S))) ?_
 filter_upwards [Ioo_mem_nhdsLT hS] with r hr
 exact cubes_aux hd hr.1 hr.2 p U hP hdisj hflat

private lemma divergence_comp_smul {φ:E d → E d} (hφ:ContDiff ℝ 1 φ) (R:ℝ) (y:E d) :
  divergence (fun x=>φ (R • x)) y = R*divergence φ (R • y):=by
 have h1:HasFDerivAt (fun x:E d=>R • x) (R • ContinuousLinearMap.id ℝ (E d)) y:=
  (hasFDerivAt_id y).const_smul R
 have h2:HasFDerivAt φ (fderiv ℝ φ (R • y)) (R • y):=(hφ.differentiable one_ne_zero (R • y)).hasFDerivAt
 have h:HasFDerivAt (fun x=>φ (R • x)) ((fderiv ℝ φ (R • y)).comp (R • ContinuousLinearMap.id ℝ (E d))) y:=
  HasFDerivAt.comp y h2 h1
 unfold divergence pd
 rw[h.fderiv,Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 change (fderiv ℝ φ (R • y) (R • EuclideanSpace.single i (1:ℝ))) i = _
 rw[map_smul]
 rfl
open scoped Pointwise in
private lemma perimeter_dilate_le (hd:1 ≤ d) {R:ℝ} (hR:0 < R) (A:Set (E d)) :
  perimeter (dilate R A)≤ oR (R^(d-1))*perimeter A:=by
 refine iSup_le fun φ=>?_
 obtain ⟨φ,h1,h2,h3⟩:=φ
 have hc:ContDiff ℝ 1 (fun x=>φ (R • x)):=h1.comp (contDiff_const_smul R)
 have hs:HasCompactSupport (fun x=>φ (R • x)):=h2.comp_homeomorph (Homeomorph.smulOfNeZero R hR.ne')
 have hset:R • A = dilate R A:=by
  ext x
  exact mem_smul_set_iff_inv_smul_mem₀ hR.ne' A x
 have hi:=Measure.setIntegral_comp_smul_of_pos volume (divergence φ) A hR
 rw[hset,finrank_euclideanSpace_fin,smul_eq_mul] at hi
 have hp:R^(d-1)*R = R^d:=by rw[←pow_succ,Nat.sub_add_cancel hd]
 have e:∫ x in dilate R A,divergence φ x = R^(d-1)*∫ x in A,divergence (fun x=>φ (R • x)) x:=by
  simp only [divergence_comp_smul h1]
  rw[integral_const_mul,hi,←mul_assoc,←mul_assoc,hp,mul_inv_cancel₀ (pow_ne_zero _ hR.ne'),one_mul]
 change oR (∫ x in dilate R A,divergence φ x)≤ _
 rw[e,ENNReal.ofReal_mul (pn hR.le _)]
 exact mul_le_mul' le_rfl (le_perimeter A hc hs fun x=>h3 _)
theorem perimeter_dilate (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (A : Set (E d)) :
    perimeter (dilate R A) = ENNReal.ofReal (R ^ (d - 1)) * perimeter A := by
 refine le_antisymm (perimeter_dilate_le hd hR A) ?_
 have h:=perimeter_dilate_le hd (inv_pos.2 hR) (dilate R A)
 have h1:dilate 1 A = A:=by
  ext x
  simp [dilate]
 rw[dilate_dilate (inv_pos.2 hR) hR,inv_mul_cancel₀ hR.ne',h1] at h
 calc oR (R^(d-1))*perimeter A
   ≤ oR (R^(d-1))*(oR (R⁻¹^(d-1))*perimeter (dilate R A)):=
    mul_le_mul' le_rfl h
  _ = perimeter (dilate R A):=by
    rw[←mul_assoc,←ENNReal.ofReal_mul (pn hR.le _),←mul_pow,mul_inv_cancel₀ hR.ne',one_pow,
     ENNReal.ofReal_one,one_mul]

/-! ### Lemma 3.1 -/
section Poly
variable {m:ℕ} {ν:Fin m → E d} {a:Fin m → ℝ}
local notation:max "Q" r:max => dilate r (poly ν a)
local notation:max "Pp" => perimeter (poly ν a)
local notation:max "Ec" g:max c:max => Cell.cellEnergy c g / (2 * Cell.S c) ^ (d - 1)
private lemma mem_dil {R:ℝ} (hR:0 < R) (x:E d) :
  x ∈ Q R ↔ ∀k,inner ℝ x (ν k)< R*a k:=by
 change (∀k,inner ℝ (R⁻¹ • x) (ν k)< a k) ↔ _
 refine forall_congr' fun k=>?_
 rw[real_inner_smul_left,inv_mul_lt_iff₀ hR]
private lemma cont_inner (v:E d):Continuous fun x:E d=>inner ℝ x v:=continuous_id.inner continuous_const
private lemma isOpen_poly':IsOpen (poly ν a):=by
 have h:poly ν a = ⋂ k,{x:E d | inner ℝ x (ν k)< a k}:=Set.ext fun x =>
  ⟨fun h=>Set.mem_iInter.2 h,fun h k=>Set.mem_iInter.1 h k⟩
 rw[h]
 exact isOpen_iInter_of_finite fun k=>isOpen_lt (cont_inner _) continuous_const
private lemma bdd_dil (hb:Bornology.IsBounded (poly ν a)) {R:ℝ} (hR:0 < R) :
  Bornology.IsBounded (Q R):=by
 obtain ⟨C,hC⟩:=isBounded_iff_forall_norm_le.1 hb
 refine isBounded_iff_forall_norm_le.2 ⟨R*C,fun x hx=>?_⟩
 have h:=hC (R⁻¹ • x) hx
 rw[norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hR] at h
 exact (inv_mul_le_iff₀ hR).1 h
private lemma vol_dil {R:ℝ} (hR:0 < R) (A:Set (E d)):vr (dilate R A)= R^d*vr A:=by
 rw[measureReal_def,volume_dilate hR,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pn hR.le _)]
 rfl
private lemma polyWall_props (R:ℝ):ContDiff ℝ ∞ (polyWall ν a R) ∧ (∀x,0 ≤ polyWall ν a R x) ∧
  ∀x,polyWall ν a R x ≤1:=
 ⟨show ContDiff ℝ ∞ fun x=>∏ k,wall (inner ℝ x (ν k)-R*a k) from
   contDiff_prod fun k _=>contDiff_wall.comp ((contDiff_id.inner ℝ contDiff_const).sub contDiff_const),
  fun _=>Finset.prod_nonneg fun _ _=>wall_nonneg _,
  fun _=>Finset.prod_le_one₀ (fun _ _=>wall_nonneg _) fun _ _=>wall_le_one _⟩
private lemma tsupport_polyWall {R:ℝ} (hR:0 < R):tsupport (polyWall ν a R)⊆Q R:=by
 have h1:tsupport (polyWall ν a R)⊆⋂ k,{x:E d | inner ℝ x (ν k)≤ R*a k-1 / 2}:=by
  refine closure_minimal (fun x hx=>Set.mem_iInter.2 fun k=>?_)
   (isClosed_iInter fun k=>isClosed_le (cont_inner _) continuous_const)
  by_contra h
  have h':R*a k-1 / 2 < inner ℝ x (ν k):=not_le.1 h
  exact hx (Finset.prod_eq_zero (Finset.mem_univ k) (wall_eq_zero li))
 intro x hx
 refine (mem_dil hR x).2 fun k=>?_
 have h2:inner ℝ x (ν k)≤ R*a k-1 / 2:=Set.mem_iInter.1 (h1 hx) k
 linarith
private lemma pow_sub_le (n:ℕ) {s t:ℝ} (hs:0 ≤ s) (hst:s ≤ t) :
  t^(n+1)-s^(n+1) ≤(n+1)*t^n*(t-s):=by
 have ht:0 ≤ t:=hs.trans hst
 induction n with
 | zero=>simp
 | succ n ih =>
  have h1:s^(n+1)*(t-s)≤ t^(n+1)*(t-s):=
   mr (pow_le_pow_left₀ hs hst _) li
  have h2:=ml ih ht
  push_cast
  calc t^(n+1+1)-s^(n+1+1)= t*(t^(n+1)-s^(n+1))+s^(n+1)*(t-s):=by ring
   _ ≤ t*((n+1)*t^n*(t-s))+t^(n+1)*(t-s):=add_le_add h2 h1
   _ = (n+1+1)*t^(n+1)*(t-s):=by ring
private lemma perimeter_poly (hd:1 ≤ d) (hν:∀k,‖ν k‖ = 1) (ha:∀k,0 < a k)
  (hb:Bornology.IsBounded (poly ν a)):Pp ≠ ⊤:=by
 obtain ⟨C,-,H⟩:=perimeter_le_of_vExc (d:=d) hd
 obtain ⟨b,hb0,hb1⟩:∃b:ℝ,0 < b ∧ ∀k,1 ≤ b*a k:=by
  have h0:∀k ∈ Finset.univ,0 ≤(a k)⁻¹:=fun k _=>(inv_pos.2 (ha k)).le
  refine ⟨1+∑k,(a k)⁻¹,by linarith [Finset.sum_nonneg h0],fun k=>?_⟩
  have h1:=Finset.single_le_sum h0 (Finset.mem_univ k)
  calc 1 = (a k)⁻¹*a k:=(inv_mul_cancel₀ (ha k).ne').symm
   _ ≤(1+∑k,(a k)⁻¹)*a k:=mr li (ha k).le
 obtain ⟨V,hV⟩:∃V,V = vr (poly ν a):=⟨_,rfl⟩
 have hV0:0 ≤ V:=by rw[hV]; exact m0
 have hvol:∀{R:ℝ},0 < R → volume (Q R) ≠ ⊤:=fun hR=>(bdd_dil hb hR).measure_lt_top.ne
 obtain ⟨M,hM⟩:∃M,M = d*2^(d-1)*(2*b)*V:=⟨_,rfl⟩
 have key:∀R:ℝ,b < R → ∀z:E d,‖z‖ ≤1 →
   vr (symmDiff (Q R) (translate (Q R) z))≤ M*R^(d-1):=by
  intro R hR z hz
  have hR0:0 < R:=hb0.trans hR
  have hRb:0 < R-b:=by linarith
  have hRb':0 < R+b:=by linarith
  have hzk:∀k,|inner ℝ z (ν k)| ≤1:=fun k =>
   (abs_real_inner_le_norm z (ν k)).trans (by rw[hν,mul_one]; exact hz)
  have hsub:symmDiff (Q R) (translate (Q R) z)
    ⊆ Q (R+b) \ Q (R-b):=by
   intro x hx
   have hin:∀k,inner ℝ (x-z) (ν k)= inner ℝ x (ν k)-inner ℝ z (ν k):=fun k=>inner_sub_left _ _ _
   have hz1:=fun k=>abs_le.1 (hzk k)
   have lo:x ∈ Q (R-b) → x ∈ Q R ∧ x-z ∈ Q R:=by
    rw[mem_dil hR0,mem_dil hR0,mem_dil hRb]
    refine fun h=>⟨fun k=>?_,fun k=>?_⟩
    ·nlinarith [h k,hb1 k]
    ·rw[hin]
     nlinarith [h k,hb1 k,(hz1 k).1]
   have h1:x ∈ Q (R+b):=by
    rw[mem_dil hRb']
    intro k
    rcases Set.mem_symmDiff.1 hx with h | h
    ·nlinarith [(mem_dil hR0 x).1 h.1 k,hb1 k]
    ·have h3:=(mem_dil hR0 (x-z)).1 h.1 k
     rw[hin] at h3
     nlinarith [hb1 k,(hz1 k).2]
   refine ⟨h1,fun h=>?_⟩
   rcases Set.mem_symmDiff.1 hx with h' | h'
   ·exact h'.2 (lo h).2
   ·exact h'.2 (lo h).1
  have hmono:Q (R-b)⊆Q (R+b):=fun x hx =>
   (mem_dil hRb' x).2 fun k=>((mem_dil hRb x).1 hx k).trans_le
    (mr li (ha k).le)
  refine (measureReal_mono hsub (measure_ne_top_of_subset Set.sdiff_subset (hvol hRb'))).trans ?_
  rw[measureReal_sdiff hmono (isOpen_dilate hRb isOpen_poly').measurableSet (hvol hRb'),vol_dil hRb',
   vol_dil hRb,←hV,←sub_mul,hM]
  have h1:=pow_sub_le (d-1) hRb.le (show R-b ≤ R+b by linarith)
  rw[Nat.sub_add_cancel hd,show ((d-1:ℕ):ℝ)+1 = d by exact_mod_cast Nat.sub_add_cancel hd,
   show R+b-(R-b)= 2*b by ring] at h1
  have h2:(R+b)^(d-1) ≤2^(d-1)*R^(d-1):=by
   rw[←mul_pow]; exact pow_le_pow_left₀ hRb'.le li _
  calc ((R+b)^d-(R-b)^d)*V ≤(d*(R+b)^(d-1)*(2*b))*V:=
     mr h1 hV0
   _ ≤(d*(2^(d-1)*R^(d-1))*(2*b))*V:=by gcongr
   _ = d*2^(d-1)*(2*b)*V*R^(d-1):=by ring
 refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H (fun n=>(n:ℝ)) (fun _=>poly ν a) (poly ν a)
  (M*vr (B1)) tendsto_natCast_atTop_atTop
  (fun _=>isOpen_poly'.measurableSet) (fun _=>hb.measure_lt_top.ne) isOpen_poly'.measurableSet
  (fun r=>by simp) ?_)
 filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop b] with n hn
 change vExc (dilate (n:ℝ) (poly ν a))≤ M*vr (B1)*(n:ℝ)^(d-1)
 unfold vExc
 refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (C:=M*(n:ℝ)^(d-1))
  measure_closedBall_lt_top fun z hz=>?_).trans_eq (by ring))
 rw[Real.norm_eq_abs,abs_of_nonneg m0]
 exact key n hn z (mem_closedBall_zero_iff.1 hz)
variable (ν a) in
/-- The conclusion of Lemma 3.1 for one `R`. -/
private def Good [NeZero d] (γ:ℝ) (c:Cell d) (C R:ℝ):Prop:=
 ∃(Ω:Set (E d)) (T K:ℝ → ℝ),IsOpen Ω ∧ Ω.Nonempty ∧
   vr (symmDiff Ω (Q R))≤ C*R^(d-1) ∧
   (∀x,(∀k,inner ℝ x (ν k)< R*a k-C) → x ∈ Ω) ∧
   (∀θ ∈ Ioc (0:ℝ) 1,Achieves Ω (T θ) (K θ)) ∧
   |T 1-seaDensity d 1*vr (Q R)| ≤ C*R^(d-1) ∧
   excess γ Ω ≤ Ec γ c*(Pp).toReal*R^(d-1)
    + C*R^(d-2)
private lemma Good.mono [NeZero d] {γ:ℝ} {c:Cell d} {C C' R:ℝ} (h:Good ν a γ c C R) (hC:C ≤ C')
  (hR:1 ≤ R):Good ν a γ c C' R:=by
 obtain ⟨Ω,T,K,h1,h2,h3,h4,h5,h6,h7⟩:=h
 have hp:∀n:ℕ,C*R^n ≤ C'*R^n:=fun n =>
  mr hC (pn (zero_le_one.trans hR) n)
 exact ⟨Ω,T,K,h1,h2,h3.trans (hp _),fun x hx=>h4 x fun k=>(hx k).trans_le li,h5,
  h6.trans (hp _),h7.trans (add_le_add le_rfl (hp _))⟩
private lemma energy_pos [NeZero d] {γ:ℝ} (hd:2 ≤ d) (hγ:1 ≤ γ) (c:Cell d) :
  0 < Ec γ c:=by
 obtain ⟨s,hs,h⟩:=cell_energy_lower (d:=d) hd hγ
 exact hs.trans_le (h c)
private lemma good_small [NeZero d] {γ:ℝ} (hd:2 ≤ d) (hγ:1 ≤ γ) (c:Cell d) (ha:∀k,0 < a k)
  (R₀:ℝ):∃C:ℝ,0 < C ∧ ∀R,1 ≤ R → R ≤ R₀ → Good ν a γ c C R:=by
 have hw:0 ≤ weylConst γ d:=weylConst_nonneg γ
 have hρ:0 ≤ seaDensity d 1:=m0
 have hV:0 ≤ vr (poly ν a):=m0
 have hX:0 ≤ |R₀|^d*vr (poly ν a):=mn (pn (abs_nonneg _) _) hV
 obtain ⟨X,hXe⟩:∃X,X = |R₀|^d*vr (poly ν a):=⟨_,rfl⟩
 rw[←hXe] at hX
 have hC:0 < (seaDensity d 1+weylConst γ d)*X+1:=
  add_pos_of_nonneg_of_pos (mn (add_nonneg hρ hw) hX) one_pos
 refine ⟨_,hC,fun R hR hRR=>?_⟩
 have hR0:0 < R:=by linarith
 have hv0:0 ≤ vr (Q R):=m0
 have hv:vr (Q R)≤ X:=by
  rw[vol_dil hR0,hXe]
  exact mr (pow_le_pow_left₀ hR0.le (hRR.trans (le_abs_self _)) _) hV
 have hp:∀n:ℕ,(seaDensity d 1+weylConst γ d)*X+1 ≤((seaDensity d 1+weylConst γ d)*X+1)*R^n:=
  fun n=>le_mul_of_one_le_right hC.le (one_le_pow₀ hR)
 have h1:=ml hv hρ
 have h2:=ml hv hw
 have h3:=mn hρ hX
 have h4:=mn hw hX
 have hr:∀β θ:ℝ,0 ≤ rieszMean β (Q R) θ:=fun β θ =>
  (rieszMean_eq_tsum β (Q R) θ).symm ▸ tsum_nonneg fun k=>Real.rpow_nonneg (le_max_right _ _) _
 refine ⟨Q R,fun _=>0,fun _=>0,isOpen_dilate hR0 isOpen_poly',
  ⟨0,(mem_dil hR0 0).2 fun k=>by rw[inner_zero_left]; exact mul_pos hR0 (ha k)⟩,?_,
  fun x hx=>(mem_dil hR0 x).2 fun k=>(hx k).trans li,fun θ _ τ=>?_,?_,?_⟩
 ·rw[symmDiff_self,Set.bot_eq_empty,measureReal_empty]
  exact hC.le.trans (hp _)
 ·change τ*0-0 ≤ rieszMean 1 _ τ
  rw[mul_zero,sub_zero]
  exact hr 1 τ
 ·change |(0:ℝ)-seaDensity d 1*vr (Q R)| ≤ _
  rw[zero_sub,abs_neg,abs_of_nonneg (mn hρ hv0)]
  refine le_trans ?_ (hp _)
  linarith
 ·have h5:0 ≤ Ec γ c*(Pp).toReal*R^(d-1):=
   mn (mn (energy_pos hd hγ c).le ENNReal.toReal_nonneg) (pn hR0.le _)
  have h6:=hp (d-2)
  have h7:=hr γ 1
  unfold excess
  linarith
private lemma good_large [NeZero d] {γ:ℝ} (hd:2 ≤ d) (hγ:1 ≤ γ) (c:Cell d) (hν:∀k,‖ν k‖ = 1)
  (hinj:Function.Injective ν) (ha:∀k,0 < a k) (hbdd:Bornology.IsBounded (poly ν a)) :
  ∃C R₀:ℝ,0 < C ∧ ∀R,1 ≤ R → R₀ ≤ R → Good ν a γ c C R:=by
 obtain ⟨C₁,R₀,hC₁,-,H⟩:=poly_cubes hd c.one_le hν hinj ha hbdd
 obtain ⟨B,hB,G⟩:=glue c
 have hd1:1 ≤ d:=by omega
 have hS0:0 < c.S:=zero_lt_one.trans_le c.one_le
 obtain ⟨V,hV⟩:∃V,V = vr (Metric.closedBall (0:E d) (d*c.S)):=⟨_,rfl⟩
 have hV0:0 ≤ V:=by rw[hV]; exact m0
 obtain ⟨ρ,hρe⟩:∃ρ,ρ = seaDensity d 1:=⟨_,rfl⟩
 have hρ:0 ≤ ρ:=by rw[hρe]; exact m0
 have hγ0:0 ≤ γ:=by linarith
 have t1:0 ≤ C₁*V:=mn hC₁.le hV0
 have t2:0 ≤ B*(C₁+C₁):=mn hB.le li
 have t3:0 ≤ ρ*(C₁*V):=mn hρ t1
 have t4:0 ≤ γ*(B*C₁):=mn hγ0 (mn hB.le hC₁.le)
 refine ⟨C₁+C₁*V+B*(C₁+C₁)+ρ*(C₁*V)+γ*(B*C₁),R₀,by linarith,fun R hR1 hR=>?_⟩
 obtain ⟨N,n,p,U,-,hdisj,hflat,hwall,h0,hnear,-,hint,hcard⟩:=H R hR
 have hR0:0 < R:=by linarith
 have hPo:IsOpen (Q R):=isOpen_dilate hR0 isOpen_poly'
 have hPb:=bdd_dil hbdd hR0
 obtain ⟨Ω,hΩ,hΩne,hΩb,heq,hst,-⟩:=G n p U (Q R) (polyWall ν a R) hPo hPb
  (polyWall_props R).1 (polyWall_props R).2.1 (polyWall_props R).2.2 (tsupport_polyWall hR0) hdisj hflat hwall
  ⟨0,(mem_dil hR0 0).2 fun k=>by rw[inner_zero_left]; exact mul_pos hR0 (ha k),h0⟩
 obtain ⟨J,hJ⟩:∃J,J = ∫ x in Q R \ ⋃ i,cubeAt (p i) (U i) c.S,
  (gradSq (polyWall ν a R) x+(1-polyWall ν a R x^2)):=⟨_,rfl⟩
 rw[←hJ] at hint hst
 choose! T K hTK using hst
 obtain ⟨q,hq⟩:∃q,q = R^(d-1):=⟨_,rfl⟩
 obtain ⟨q',hq'⟩:∃q',q' = R^(d-2):=⟨_,rfl⟩
 have hq0:0 ≤ q':=by rw[hq']; exact pn hR0.le _
 have hqq:q' ≤ q:=by rw[hq,hq']; exact pow_le_pow_right₀ hR1 (by omega)
 rw[←hq'] at hint
 rw[←hq] at hcard
 have hΩv:volume Ω ≠ ⊤:=hΩb.measure_lt_top.ne
 have hsub:symmDiff Ω (Q R)⊆⋃ i,cubeAt (p i) (U i) c.S:=by
  intro x hx
  by_contra hno
  have h:=heq x fun i hi=>hno (mem_iUnion.2 ⟨i,hi⟩)
  rcases Set.mem_symmDiff.1 hx with ⟨h1,h2⟩ | ⟨h1,h2⟩
  ·exact h2 (h.1 h1)
  ·exact h2 (h.2 h1)
 have hcv:∀i,vr (cubeAt (p i) (U i) c.S)≤ V:=by
  intro i
  refine (measureReal_mono (cubeAt_subset hd1 hS0.le _ _) measure_closedBall_lt_top.ne).trans_eq ?_
  rw[hV,measureReal_def,measureReal_def,Measure.addHaar_closedBall_center]
 have hub:Bornology.IsBounded (⋃ i,cubeAt (p i) (U i) c.S):=
  Bornology.isBounded_iUnion.2 fun i=>Metric.isBounded_closedBall.subset (cubeAt_subset hd1 hS0.le _ _)
 have hsd:vr (symmDiff Ω (Q R))≤ C₁*V*q:=by
  calc vr (symmDiff Ω (Q R))≤ vr (⋃ i,cubeAt (p i) (U i) c.S):=
     measureReal_mono hsub hub.measure_lt_top.ne
   _ ≤ ∑i,vr (cubeAt (p i) (U i) c.S):=measureReal_iUnion_fintype_le _
   _ ≤ ∑_i:Fin n,V:=Finset.sum_le_sum fun i _=>hcv i
   _ = n*V:=by rw[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   _ ≤ C₁*q*V:=mr hcard hV0
   _ = C₁*V*q:=by ring
 have hq1:0 ≤ q:=hq0.trans hqq
 have s0:=mn hC₁.le hq1
 have s1:=mn t1 hq1
 have s2:=mn t2 hq1
 have s3:=mn t3 hq1
 have s4:=mn t4 hq1
 refine ⟨Ω,T,K,hΩ,hΩne,?_,fun x hx=>?_,fun θ hθ=>(hTK θ hθ).1,?_,?_⟩
 ·rw[←hq]
  linarith
 ·refine (heq x fun i hi=>?_).2 ((mem_dil hR0 x).2 fun k=>(hx k).trans_le li)
  obtain ⟨k,hk⟩:=hnear i x hi
  have:=hx k
  linarith
 ·have h1:=(hTK 1 ⟨zero_lt_one,le_rfl⟩).2.2
  have h2:=abs_measureReal_sub_le_measureReal_symmDiff' hΩ.measurableSet.nullMeasurableSet
   hPo.measurableSet.nullMeasurableSet hΩv hPb.measure_lt_top.ne
  rw[←hq]
  rw[←hρe] at h1 ⊢
  have h3:B*(n+J)≤ B*(C₁*q+C₁*q):=ml
   (add_le_add hcard (hint.trans (ml hqq hC₁.le))) hB.le
  have h4:=ml (h2.trans hsd) hρ
  have h5:ρ*|vr Ω-vr (Q R)|
    = |ρ*vr Ω-ρ*vr (Q R)|:=by
   rw[←mul_sub,abs_mul,abs_of_nonneg hρ]
  have h6:=abs_sub_le (T 1) (ρ*vr Ω) (ρ*vr (Q R))
  linarith
 ·have hper:=perimeter_poly hd1 hν ha hbdd
  have hc1:=cubes_le_perimeter hd hS0 p U hPo.measurableSet hdisj hflat
  rw[perimeter_dilate hd1 hR0,ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hper),
   ENNReal.toReal_mul,ENNReal.toReal_ofReal (pn hR0.le _),←hq] at hc1
  have hX:0 < (2*c.S)^(d-1):=pow_pos li _
  have hE:=energy_pos hd hγ c
  haveI:=isFiniteMeasure_rieszMeasure hγ
  have hi:Integrable (fun θ=>(n:ℝ)*(c.sea θ+c.states θ)) (rieszMeasure γ):=
   (c.integrable hγ).const_mul _
  have hex:=excess_le_of_achieves (e:=fun θ=>n*(c.sea θ+c.states θ)+B*(C₁*q')) hd1 hγ hΩ hΩne
   hΩv (hi.add (integrable_const _)) fun θ hθ=>⟨T θ,K θ,(hTK θ hθ).1,(hTK θ hθ).2.1.trans
    (add_le_add le_rfl (ml hint hB.le))⟩
  rw[integral_add hi (integrable_const _),integral_const_mul,integral_const,measureReal_def,
   rieszMeasure_univ hγ,ENNReal.toReal_ofReal hγ0,smul_eq_mul] at hex
  have hn:n*c.cellEnergy γ
    ≤ Ec γ c*(Pp).toReal*q:=by
   calc n*c.cellEnergy γ = Ec γ c*(n*(2*c.S)^(d-1)):=by
         rw[div_mul_eq_mul_div,eq_div_iff hX.ne']; ring
    _ ≤ Ec γ c*(q*(Pp).toReal):=
      ml hc1 hE.le
    _ = _:=by ring
  have hex':excess γ Ω ≤ n*c.cellEnergy γ+γ*(B*(C₁*q')):=hex
  rw[←hq,←hq']
  have r0:=mn hC₁.le hq0
  have r1:=mn t1 hq0
  have r2:=mn t2 hq0
  have r3:=mn t3 hq0
  linarith
end Poly
/-- **Lemma 3.1** of the paper, in another form: for a bounded convex open polytope `Π` that contains the origin (normals
`ν_k`, distances `a_k` of the faces) and every cell there are for all `R ≥ 1` open sets `Ω_R` close to `R Π` whose excess
`𝒳_γ(Ω_R)` is at most `Σ/(2S)^{d-1} Per(Π) R^{d-1} + C R^{d-2}`. Of the states only the bound for `S_1(Ω_R,·)` by their
trace and kinetic energy is stated (`Achieves`). -/
theorem lemma_3_1 [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (c : Cell d) {m : ℕ} {ν : Fin m → E d}
    {a : Fin m → ℝ} (hν : ∀ k, ‖ν k‖ = 1) (hinj : Function.Injective ν) (ha : ∀ k, 0 < a k)
    (hbdd : Bornology.IsBounded (poly ν a)) : perimeter (poly ν a) ≠ ⊤ ∧
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∃ (Ω : Set (E d)) (T K : ℝ → ℝ), IsOpen Ω ∧ Ω.Nonempty ∧
      volume.real (symmDiff Ω (dilate R (poly ν a))) ≤ C * R ^ (d - 1) ∧
      (∀ x, (∀ k, inner ℝ x (ν k) < R * a k - C) → x ∈ Ω) ∧
      (∀ θ ∈ Ioc (0 : ℝ) 1, Achieves Ω (T θ) (K θ)) ∧
      |T 1 - seaDensity d 1 * volume.real (dilate R (poly ν a))| ≤ C * R ^ (d - 1) ∧
      excess γ Ω ≤ c.cellEnergy γ / (2 * c.S) ^ (d - 1) * (perimeter (poly ν a)).toReal * R ^ (d - 1)
        + C * R ^ (d - 2) := by
 refine ⟨perimeter_poly (by omega) hν ha hbdd,?_⟩
 obtain ⟨C₁,R₀,hC₁,H₁⟩:=good_large hd hγ c hν hinj ha hbdd
 obtain ⟨C₂,-,H₂⟩:=good_small (ν:=ν) hd hγ c ha R₀
 refine ⟨max C₁ C₂,lt_max_of_lt_left hC₁,fun R hR=>?_⟩
 have h:Good ν a γ c (max C₁ C₂) R:=by
  rcases le_total R₀ R with h | h
  ·exact (H₁ R hR h).mono (le_max_left _ _) hR
  ·exact (H₂ R hR h).mono (le_max_right _ _) hR
 exact h

/-- **Lemma 3.2** of the paper, for `d ≥ 2` and `γ ≥ 1`: `s_{γ,d} > 0`, and for every bounded convex open polytope `Π`
that contains the origin
and every `ξ > 0` there are open sets close to `R Π` with `𝒳_γ(Ω_R) ≤ (s_{γ,d} + ξ) Per(Π) R^{d-1} + C R^{d-2}`. -/
theorem lemma_3_2 [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) : 0 < surfaceConst γ d ∧
    ∀ (m : ℕ) (ν : Fin m → E d) (a : Fin m → ℝ), (∀ k, ‖ν k‖ = 1) → Function.Injective ν → (∀ k, 0 < a k) →
      Bornology.IsBounded (poly ν a) → ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∃ Ω : Set (E d),
        IsOpen Ω ∧ Ω.Nonempty ∧ volume.real (symmDiff Ω (dilate R (poly ν a))) ≤ C * R ^ (d - 1) ∧
        excess γ Ω ≤ (surfaceConst γ d + ξ) * (perimeter (poly ν a)).toReal * R ^ (d - 1) + C * R ^ (d - 2) := by
 refine ⟨surfaceConst_pos hd hγ,fun m ν a hν hinj ha hbdd ξ hξ=>?_⟩
 obtain ⟨c,hc⟩:=exists_cell_lt (d:=d) hd hγ hξ
 obtain ⟨-,C,hC,H⟩:=lemma_3_1 hd hγ c hν hinj ha hbdd
 refine ⟨C,hC,fun R hR=>?_⟩
 obtain ⟨Ω,T,K,h1,h2,h3,-,-,-,h7⟩:=H R hR
 refine ⟨Ω,h1,h2,h3,h7.trans (add_le_add ?_ le_rfl)⟩
 have hX:0 < (2*c.S)^(d-1):=pow_pos (by linarith [c.one_le]) _
 exact mr (mr ((div_le_iff₀ hX).2 hc) ENNReal.toReal_nonneg)
  (pn li _)

/-- Proposition 4.1 for nonempty sets. -/
private theorem proposition_4_1_nonempty [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {En : ℕ → Set (E d)} (hopen : ∀ n, IsOpen (En n)) (hne : ∀ n, (En n).Nonempty)
    {C₀ : ℝ} (hvol : ∀ n, volume (En n) ≤ ENNReal.ofReal C₀) {A : Set (E d)} (hA : MeasurableSet A)
    (hconv : TendstoL1loc En A) :
    (surfaceConst γ d : EReal) * (perimeter A : EReal)
      ≤ liminf (fun n => ((excess γ (dilate (R n) (En n)) / R n ^ (d - 1) : ℝ) : EReal)) atTop := by
 by_contra hcon
 rw[not_le] at hcon
 obtain ⟨M,hM1,hM2⟩:=EReal.lt_iff_exists_real_btwn.1 hcon
 have hf:=Filter.frequently_lt_of_liminf_lt (h:=hM1)
 obtain ⟨φ,hφ,hφ2⟩:=Filter.extraction_of_frequently_atTop (hf.and_eventually (hR.eventually_gt_atTop 0))
 have hA0:∀B:Set (E d),translate B (-(0:E d))= B:=fun B=>by
  ext x
  simp [translate]
 have hcore:=profiles_core hd hγ hDG (R:=fun n=>R (φ n)) (hR.comp hφ.tendsto_atTop) (fun n=>(hφ2 n).2)
  (En:=fun n=>En (φ n)) (fun n=>hopen _) (fun n=>hne _) (fun n=>hvol _) (M:=M)
  (fun n=>((div_lt_iff₀ (pow_pos (hφ2 n).2 _)).1 (EReal.coe_lt_coe_iff.1 (hφ2 n).1)).le)
  (K:=1) (fun _ _=>0) (fun k l hkl=>absurd (Subsingleton.elim k l) hkl) (fun _=>A) (fun _=>hA)
  (fun _=>by
   simp only [hA0]
   exact fun r=>(hconv r).comp hφ.tendsto_atTop)
 have h1:perimeter A ≠ ⊤:=hcore.1 0
 have h2:=hcore.2
 rw[Fin.sum_univ_one] at h2
 rw[←EReal.coe_ennreal_toReal h1,←EReal.coe_mul,EReal.coe_lt_coe_iff] at hM2
 exact absurd h2 (not_le.2 hM2)

/-- **Proposition 4.1**. Let `d ≥ 2`, `γ ≥ 1`, `R_n → ∞`, let `E_n` be open sets of bounded volume and `A` a measurable set
with `1_{E_n} → 1_A` in `L¹_loc`. Then `s_{γ,d} Per(A) ≤ liminf R_n^{-(d-1)} 𝒳_γ(R_n E_n)`, in the extended reals, where
`𝒳_γ` is the excess.
Assumed: De Giorgi's structure theorem. -/
theorem proposition_4_1 [NeZero d] {γ : ℝ} (hd : 2 ≤ d) (hγ : 1 ≤ γ) (hDG : DeGiorgiStructure d) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {En : ℕ → Set (E d)} (hopen : ∀ n, IsOpen (En n))
    {C₀ : ℝ} (hvol : ∀ n, volume (En n) ≤ ENNReal.ofReal C₀) {A : Set (E d)} (hA : MeasurableSet A)
    (hconv : TendstoL1loc En A) :
    (surfaceConst γ d : EReal) * (perimeter A : EReal)
      ≤ liminf (fun n => ((excess γ (dilate (R n) (En n)) / R n ^ (d - 1) : ℝ) : EReal)) atTop := by
  by_cases h : ∃ᶠ n in atTop, En n = ∅
  · rw [perimeter_of_null (null_of_frequently_empty hconv h)]
    simp only [EReal.coe_ennreal_zero, mul_zero]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hR.eventually_gt_atTop 0] with n hn
    have hv : volume (dilate (R n) (En n)) ≠ ⊤ := by
      rw [volume_dilate hn]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hvol n))
    have h0 := term_nonpos hd hγ (isOpen_dilate hn (hopen n)) hv one_pos
    have h1 : 0 ≤ excess γ (dilate (R n) (En n)) := by
      simp only [Real.one_rpow, one_mul, mul_one] at h0
      unfold excess
      linarith
    exact_mod_cast div_nonneg h1 (pow_nonneg hn.le _)
  · rw [not_frequently] at h
    obtain ⟨En', C, hev, h1, h2, h3, h4⟩ := exists_nonempty_seq hopen hvol hconv h
    refine le_trans (proposition_4_1_nonempty hd hγ hDG hR h1 h2 h3 hA h4) (le_of_eq ?_)
    exact liminf_congr (hev.mono fun n hn => by rw [hn])

end OptimalBalls

end
