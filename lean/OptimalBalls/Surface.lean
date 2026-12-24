-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import OptimalBalls.Kernel
public import OptimalBalls.LayerCake

/-! # The excess controls `|Ω △ (Ω + z)|` -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace OptimalBalls

variable {d : ℕ}

/-- `V(Ω) = ∫_{|z| ≤ 1} |Ω △ (Ω + z)| dz`. -/
def vExc (Ω : Set (E d)) : ℝ := ∫ z in Metric.closedBall (0 : E d) 1, volume.real (symmDiff Ω (translate Ω z))

local notation:max "𝟙[" A "]" => Set.indicator A (fun _ => (1 : ℂ))
local notation "cj" => starRingEnd ℂ
local notation "π" => Real.pi
local notation "oR" => ENNReal.ofReal
local notation:max "ee" t:max => Complex.exp (((t : ℝ) : ℂ) * Complex.I)
local notation "SC" => Finset.sum_congr rfl
local notation:max "vR" a:max => volume.real a
local notation:max "Ig" f:max => Integrable f
local notation:max "sS" t:max p:max => (2 * max (t - kin p) 0)
local notation:max "tT" t:max k:max => (2 * max (kin k - t) 0)

private lemma icg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E d → F} (h : ∀ x, f x = g x) :
    ∫ x, f x = ∫ x, g x := integral_congr_ae (ae_of_all _ h)

private lemma cj_e (t:ℝ):cj (ee t)=ee (-t):=by
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring
private lemma norm_one_sub_e (t:ℝ):‖1-ee t‖^2=2*(1-Real.cos t):=by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im]
  linear_combination Real.sin_sq_add_cos_sq t
private lemma norm_sub_expand (a b:ℂ):‖a-b‖^2=‖a‖^2-2*(cj b*a).re+‖b‖^2:=by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring
private lemma ft (u:E d→ℂ) (k:E d):
    𝓕 u k=∫ x,ee (-2*π*inner ℝ x k)*u x:=
  Real.fourier_eq' u k
private lemma char_int {u:E d→ℂ} (hu:Ig u) {t:E d→ℝ} (ht:Continuous t):
    Ig (fun x=>ee (t x)*u x):=by
  have hc:Continuous fun x=>ee (t x):=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ht).mul continuous_const)
  exact hu.bdd_mul (c:=1) hc.aestronglyMeasurable
    (ae_of_all _ fun x=>(Complex.norm_exp_ofReal_mul_I (t x)).le)
private lemma cph (k:E d):Continuous fun x:E d=>-2*π*inner ℝ x k:=by fun_prop
private lemma ft_shift (u:E d→ℂ) (z K:E d):
    𝓕 (fun x=>u (x-z)) K
      =ee (-2*π*inner ℝ z K)*𝓕 u K:=by
  rw [ft,ft,← integral_const_mul]
  rw [← integral_sub_right_eq_self (fun x=>ee (-2*π*inner ℝ z K)*
    (ee (-2*π*inner ℝ x K)*u x)) z]
  refine icg fun x=>?_
  beta_reduce
  rw [← mul_assoc,← Complex.exp_add,inner_sub_left]
  congr 2
  push_cast
  ring
private lemma ft_mod (u:E d→ℂ) (p k:E d):
    𝓕 (fun x=>ee (2*π*inner ℝ x p)*u x) k=𝓕 u (k-p):=by
  rw [ft,ft]
  refine icg fun x=>?_
  beta_reduce
  rw [← mul_assoc,← Complex.exp_add,inner_sub_right]
  congr 2
  push_cast
  ring
private lemma ft_sum {ι:Type} [Fintype ι] {G:ι→E d→ℂ} (hG:∀ l,Ig (G l)) (a:ι→ℂ) (k:E d):
    𝓕 (fun x=>∑ l,a l*G l x) k=∑ l,a l*𝓕 (G l) k:=by
  rw [ft]
  have h:(fun x=>ee (-2*π*inner ℝ x k)*∑ l,a l*G l x)
      =fun x=>∑ l,a l*(ee (-2*π*inner ℝ x k)*G l x):=by
    funext x
    rw [Finset.mul_sum]
    exact SC fun l _=>by ring
  rw [h,integral_finsetSum _ (fun l _=>(char_int (hG l) (cph k)).const_mul (a l))]
  refine SC fun l _=>?_
  rw [integral_const_mul,ft]
private lemma ft_sub {u v:E d→ℂ} (hu:Ig u) (hv:Ig v) (k:E d):
    𝓕 (fun x=>u x-v x) k=𝓕 u k-𝓕 v k:=by
  rw [ft,ft,ft,← integral_sub (char_int hu (cph k)) (char_int hv (cph k))]
  refine icg fun x=>?_
  beta_reduce
  ring
private lemma ft_cont {u:E d→ℂ} (hu:Ig u):Continuous (𝓕 u):=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hu
private lemma sq_int {u:E d→ℂ} (hu:MemLp u 2):Ig fun x=>‖u x‖^2:=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
private lemma ip_int {u v:E d→ℂ} (hu:MemLp u 2) (hv:MemLp v 2):Ig fun x=>cj (u x)*v x:=
  hu.star.integrable_mul hv
private lemma int_norm_sub {u v:E d→ℂ} (hu:MemLp u 2) (hv:MemLp v 2):
    ∫ x,‖u x-v x‖^2=(∫ x,‖u x‖^2)-2*(ip v u).re+∫ x,‖v x‖^2:=by
  have h1:Ig fun x=>(cj (v x)*u x).re:=(ip_int hv hu).re
  have h2:∫ x,(cj (v x)*u x).re=(ip v u).re:=by
    have h:=integral_re (ip_int hv hu)
    exact h
  have h3:∫ x,‖u x-v x‖^2=∫ x,(‖u x‖^2-2*(cj (v x)*u x).re+‖v x‖^2):=
    icg fun x=>norm_sub_expand (u x) (v x)
  have h4:Ig fun x=>‖u x‖^2-2*(cj (v x)*u x).re:=(sq_int hu).sub (h1.const_mul 2)
  rw [h3,integral_add h4 (sq_int hv),
    integral_sub (sq_int hu) (h1.const_mul 2),integral_const_mul,h2]
private lemma ip_self (u:E d→ℂ):ip u u=((∫ x,‖u x‖^2:ℝ):ℂ):=by
  rw [← integral_complex_ofReal]
  refine icg fun x=>?_
  beta_reduce
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
private lemma ind_mem {A:Set (E d)} (hA:MeasurableSet A) (hv:volume A≠⊤):
    Ig 𝟙[A]∧MemLp 𝟙[A] 2:=
  ⟨memLp_one_iff_integrable.1 (memLp_indicator_const 1 hA.nullMeasurableSet (1:ℂ) (Or.inr hv)),
    memLp_indicator_const 2 hA.nullMeasurableSet (1:ℂ) (Or.inr hv)⟩
private lemma ind_sub_sq (A B:Set (E d)) (x:E d):
    ‖𝟙[A] x-𝟙[B] x‖^2=(symmDiff A B).indicator (1:E d→ℝ) x:=by
  by_cases a:x∈A <;> by_cases b:x∈B <;> simp [Set.indicator,Set.mem_symmDiff,a,b]
private lemma ind_sq (A:Set (E d)) (x:E d):‖𝟙[A] x‖^2=A.indicator (1:E d→ℝ) x:=by
  by_cases a:x∈A <;> simp [Set.indicator,a]
private lemma ofReal_int_le {u:E d→ℝ} (hu:∀ x,0≤u x):
    oR (∫ x,u x)≤∫⁻ x,oR (u x):=by
  by_cases h:Ig u
  · exact (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ hu)).le
  · simp [integral_undef h]
theorem symmDiff_fourier {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) (z : E d) :
    Integrable (fun K => ‖𝓕 (Ω.indicator (fun _ => (1 : ℂ))) K‖ ^ 2) ∧
    volume.real (symmDiff Ω (translate Ω z)) =
      ∫ K : E d, 2 * (1 - Real.cos (2 * Real.pi * inner ℝ K z)) * ‖𝓕 (Ω.indicator (fun _ => (1 : ℂ))) K‖ ^ 2 := by
  obtain ⟨i1,m1⟩:=ind_mem hΩ hvol
  refine ⟨sq_int (plancherel i1 m1).1,?_⟩
  have hT:translate Ω z=(fun x=>x+-z) ⁻¹' Ω:=by
    ext x
    change x-z∈Ω↔x+-z∈Ω
    rw [sub_eq_add_neg]
  have hTm:MeasurableSet (translate Ω z):=by
    rw [hT]
    exact (measurable_id.add_const (-z)) hΩ
  have hTv:volume (translate Ω z)≠⊤:=by
    rw [hT,measure_preimage_add_right]
    exact hvol
  obtain ⟨i2,m2⟩:=ind_mem hTm hTv
  have hs:(𝟙[translate Ω z]:E d→ℂ)=fun x=>𝟙[Ω] (x-z):=by
    funext x
    by_cases h:x-z∈Ω
    · rw [indicator_of_mem h,indicator_of_mem (show x∈translate Ω z from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show x ∉ translate Ω z from h)]
  have hP:=(plancherel (f:=fun x=>𝟙[Ω] x-𝟙[translate Ω z] x) (i1.sub i2) (m1.sub m2)).2
  have hR:∫ x,‖𝟙[Ω] x-𝟙[translate Ω z] x‖^2=vR (symmDiff Ω (translate Ω z)):=by
    rw [← integral_indicator_one (hΩ.symmDiff hTm)]
    exact icg fun x=>ind_sub_sq Ω (translate Ω z) x
  rw [← hR,← hP]
  refine icg fun K=>?_
  beta_reduce
  have hc:Real.cos (2*π*inner ℝ K z)=Real.cos (-2*π*inner ℝ z K):=by
    rw [← Real.cos_neg,real_inner_comm z K]
    congr 1
    ring
  rw [ft_sub i1 i2 K,hs,ft_shift 𝟙[Ω] z K,hc,← norm_one_sub_e,← mul_pow,← norm_mul]
  congr 2
  ring
private lemma kin_nonneg (k:E d):0≤kin k:=sq_nonneg _
private lemma kin_cont:Continuous (kin:E d→ℝ):=by
  unfold kin
  exact (continuous_const.mul continuous_norm).pow 2
private lemma min_kin_int {f:E d→ℝ} (hf:Ig f):Ig fun K=>min (kin K) 1*f K:=by
  refine hf.bdd_mul (c:=1) (kin_cont.min continuous_const).aestronglyMeasurable (ae_of_all _ fun K=>?_)
  rw [Real.norm_of_nonneg (le_min (kin_nonneg K) zero_le_one)]
  exact min_le_right _ _
private lemma cos_bound {K z:E d} (hz:‖z‖≤1):
    2*(1-Real.cos (2*π*inner ℝ K z))≤4*min (kin K) 1:=by
  have h1:=Real.one_sub_sq_div_two_le_cos (x:=2*π*inner ℝ K z)
  have h2:=Real.neg_one_le_cos (2*π*inner ℝ K z)
  have h3:|(inner ℝ K z:ℝ)|≤‖K‖:=
    (abs_real_inner_le_norm K z).trans (mul_le_of_le_one_right (norm_nonneg K) hz)
  have h4:(2*π*inner ℝ K z)^2≤kin K:=by
    have h5:(inner ℝ K z:ℝ)^2≤‖K‖^2:=by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    calc (2*π*inner ℝ K z)^2=(2*π)^2*(inner ℝ K z:ℝ)^2:=by ring
      _≤(2*π)^2*‖K‖^2:=mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
      _=kin K:=by unfold kin; ring
  have h6:=kin_nonneg K
  rcases le_total (kin K) 1 with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith
theorem vExc_le_fourier : ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set (E d), MeasurableSet Ω → volume Ω ≠ ⊤ →
    vExc Ω ≤ C * ∫ K : E d, min (kin K) 1 * ‖𝓕 (Ω.indicator (fun _ => (1 : ℂ))) K‖ ^ 2 := by
  have hB:(0:ℝ)≤vR (Metric.closedBall (0:E d) 1):=measureReal_nonneg
  refine ⟨4*vR (Metric.closedBall (0:E d) 1)+1,by linarith,fun Ω hΩ hvol=>?_⟩
  have hI:=min_kin_int (symmDiff_fourier hΩ hvol 0).1
  have h0:0≤∫ K:E d,min (kin K) 1*‖𝓕 𝟙[Ω] K‖^2:=
    integral_nonneg fun K=>mul_nonneg (le_min (kin_nonneg K) zero_le_one) (sq_nonneg _)
  have hz:∀ z∈Metric.closedBall (0:E d) 1,‖vR (symmDiff Ω (translate Ω z))‖
      ≤4*∫ K:E d,min (kin K) 1*‖𝓕 𝟙[Ω] K‖^2:=by
    intro z hz
    rw [Real.norm_of_nonneg measureReal_nonneg,(symmDiff_fourier hΩ hvol z).2,← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun K=>?_) (hI.const_mul 4) (ae_of_all _ fun K=>?_)
    · have:=Real.cos_le_one (2*π*inner ℝ K z)
      exact mul_nonneg (by linarith) (sq_nonneg _)
    · beta_reduce
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (cos_bound (mem_closedBall_zero_iff.1 hz)) (sq_nonneg _)
  have hV:=norm_setIntegral_le_of_norm_le_const ((isCompact_closedBall (0:E d) 1).measure_lt_top (μ:=volume)) hz
  have hV':=(Real.le_norm_self (vExc Ω)).trans hV
  nlinarith [hV',h0]
section Family
variable {Ω:Set (E d)} {ι:Type} [Fintype ι] {G:ι→E d→ℂ}
private def ep (Ω:Set (E d)) (p x:E d):ℂ:=
  ee (2*π*inner ℝ x p)*𝟙[Ω] x
private def fp (G:ι→E d→ℂ) (p x:E d):ℂ:=∑ l,cj (𝓕 (G l) p)*G l x
private def gm (G:ι→E d→ℂ) (k p:E d):ℂ:=∑ l,cj (𝓕 (G l) p)*𝓕 (G l) k
private def md (G:ι→E d→ℂ) (p:E d):ℝ:=∑ l,‖𝓕 (G l) p‖^2
private lemma test_mem {u:E d→ℂ} (hu:u∈testFunctions Ω):
    Ig u∧MemLp u 2∧u∈testFunctions (univ:Set (E d)):=by
  have h:ContDiff ℝ ∞ u∧HasCompactSupport u∧tsupport u ⊆ Ω:=hu
  have h':ContDiff ℝ ∞ u∧HasCompactSupport u∧tsupport u ⊆ (univ:Set (E d)):=
    ⟨h.1,h.2.1,subset_univ _⟩
  exact ⟨h.1.continuous.integrable_of_hasCompactSupport h.2.1,
    h.1.continuous.memLp_of_hasCompactSupport h.2.1,h'⟩
private lemma tm (hG:IsBessel Ω G) (l:ι):Ig (G l)∧MemLp (G l) 2:=
  ⟨(test_mem (hG.mem l)).1,(test_mem (hG.mem l)).2.1⟩
private lemma ep_norm (p x:E d):‖ep Ω p x‖=‖𝟙[Ω] x‖:=by
  rw [ep,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
private lemma ep_mem (hΩ:MeasurableSet Ω) (hvol:volume Ω≠⊤) (p:E d):
    Ig (ep Ω p)∧MemLp (ep Ω p) 2∧∫ x,‖ep Ω p x‖^2=vR Ω:=by
  obtain ⟨i1,m1⟩:=ind_mem hΩ hvol
  have h:Ig (ep Ω p):=char_int (t:=fun x=>2*π*inner ℝ x p) i1 (by fun_prop)
  refine ⟨h,m1.of_le h.1 (ae_of_all _ fun x=>(ep_norm p x).le),?_⟩
  rw [← integral_indicator_one hΩ]
  refine icg fun x=>?_
  beta_reduce
  rw [ep_norm,ind_sq]
private lemma fp_mem (hG:∀ l,Ig (G l)∧MemLp (G l) 2) (p:E d):
    Ig (fp G p)∧MemLp (fp G p) 2:=
  ⟨integrable_finsetSum _ fun l _=>(hG l).1.const_mul _,memLp_finsetSum _ fun l _=>(hG l).2.const_mul _⟩
private lemma ip_ep {u:E d→ℂ} (hu:u∈testFunctions Ω) (p:E d):ip u (ep Ω p)=cj (𝓕 u p):=by
  have h:ContDiff ℝ ∞ u∧HasCompactSupport u∧tsupport u ⊆ Ω:=hu
  rw [ft,← integral_conj]
  refine icg fun x=>?_
  beta_reduce
  have ht:-(-2*π*inner ℝ x p)=2*π*inner ℝ x p:=by ring
  rw [map_mul,cj_e,ht,ep]
  by_cases hx:x∈Ω
  · rw [indicator_of_mem hx]
    ring
  · have h0:u x=0:=image_eq_zero_of_notMem_tsupport fun h'=>hx (h.2.2 h')
    rw [h0,map_zero,zero_mul,mul_zero]
private lemma ip_fp (hG:∀ l,Ig (G l)∧MemLp (G l) 2) (p:E d) {h:E d→ℂ} (hh:MemLp h 2):
    ip (fp G p) h=∑ l,𝓕 (G l) p*ip (G l) h:=by
  have e:∀ x,cj (fp G p x)*h x=∑ l,𝓕 (G l) p*(cj (G l x)*h x):=by
    intro x
    rw [fp,map_sum,Finset.sum_mul]
    refine SC fun l _=>?_
    rw [map_mul,Complex.conj_conj,mul_assoc]
  calc ip (fp G p) h=∫ x,∑ l,𝓕 (G l) p*(cj (G l x)*h x):=icg e
    _=∑ l,∫ x,𝓕 (G l) p*(cj (G l x)*h x):=
        integral_finsetSum _ fun l _=>(ip_int (hG l).2 hh).const_mul _
    _=_:=SC fun l _=>integral_const_mul _ _
private lemma fp_sq_le (hG:IsBessel Ω G) (p:E d):∫ x,‖fp G p x‖^2≤ md G p:=by
  have hg:=tm hG
  have hm:=(fp_mem hg p).2
  have hb:=hG.bessel _ hm
  have h1:∫ x,‖fp G p x‖^2=∑ l,(𝓕 (G l) p*ip (G l) (fp G p)).re:=by
    rw [← Complex.re_sum,← ip_fp hg p hm,ip_self,Complex.ofReal_re]
  have h2:∑ l,(𝓕 (G l) p*ip (G l) (fp G p)).re
      ≤∑ l,(‖𝓕 (G l) p‖^2/2+‖ip (G l) (fp G p)‖^2/2):=by
    refine Finset.sum_le_sum fun l _=>?_
    have h3:=Complex.re_le_norm (𝓕 (G l) p*ip (G l) (fp G p))
    rw [norm_mul] at h3
    nlinarith [sq_nonneg (‖𝓕 (G l) p‖-‖ip (G l) (fp G p)‖)]
  have h4:∑ l,(‖𝓕 (G l) p‖^2/2+‖ip (G l) (fp G p)‖^2/2)
      =(md G p+∑ l,‖ip (G l) (fp G p)‖^2)/2:=by
    rw [md,← Finset.sum_add_distrib,Finset.sum_div]
    exact SC fun l _=>by ring
  linarith
private lemma ep_sub_fp_le (hΩ:MeasurableSet Ω) (hvol:volume Ω≠⊤) (hG:IsBessel Ω G) (p:E d):
    ∫ x,‖ep Ω p x-fp G p x‖^2≤vR Ω-md G p:=by
  have hg:=tm hG
  obtain ⟨-,he,hv⟩:=ep_mem hΩ hvol p
  have h1:(ip (fp G p) (ep Ω p)).re=md G p:=by
    rw [ip_fp hg p he,Complex.re_sum]
    refine SC fun l _=>?_
    rw [ip_ep (hG.mem l),Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [int_norm_sub he (fp_mem hg p).2,hv,h1]
  linarith [fp_sq_le hG p]
private lemma lint_le {u v:E d→ℂ} (i:Ig u) (m:MemLp u 2) (hf:∀ k,𝓕 u k=v k) {c:ℝ}
    (h:∫ x,‖u x‖^2≤ c):∫⁻ k,oR (‖v k‖^2)≤ENNReal.ofReal c:=by
  obtain rfl:𝓕 u=v:=funext hf
  have hP:=plancherel i m
  rw [← ofReal_integral_eq_lintegral_ofReal (sq_int hP.1) (ae_of_all _ fun k=>sq_nonneg _),hP.2]
  exact ENNReal.ofReal_le_ofReal h
private lemma ft_fp (hG:IsBessel Ω G) (p k:E d):𝓕 (fp G p) k=gm G k p:=
  ft_sum (fun l=>(tm hG l).1) (fun l=>cj (𝓕 (G l) p)) k
private lemma lint_gm (hG:IsBessel Ω G) (p:E d):
    ∫⁻ k,oR (‖gm G k p‖^2)≤oR (md G p):=
  lint_le (v:=fun k=>gm G k p) (fp_mem (tm hG) p).1 (fp_mem (tm hG) p).2 (ft_fp hG p) (fp_sq_le hG p)
private lemma lint_sub (hΩ:MeasurableSet Ω) (hvol:volume Ω≠⊤) (hG:IsBessel Ω G) (p:E d):
    ∫⁻ k,oR (‖𝓕 𝟙[Ω] (k-p)-gm G k p‖^2)≤oR (vR Ω-md G p):=by
  obtain ⟨i,m⟩:=fp_mem (tm hG) p
  obtain ⟨i',m',-⟩:=ep_mem hΩ hvol p
  refine lint_le (u:=fun x=>ep Ω p x-fp G p x) (v:=fun k=>𝓕 𝟙[Ω] (k-p)-gm G k p)
    (i'.sub i) (m'.sub m) (fun k=>?_) (ep_sub_fp_le hΩ hvol hG p)
  rw [ft_sub i' i k,ft_fp hG]
  exact congrArg (·-gm G k p) (ft_mod 𝟙[Ω] p k)
private lemma gm_symm (k p:E d):‖gm G k p‖=‖gm G p k‖:=by
  have h:gm G k p=cj (gm G p k):=by
    unfold gm
    rw [map_sum]
    refine SC fun l _=>?_
    rw [map_mul,Complex.conj_conj,mul_comm]
  rw [h,Complex.norm_conj]
private lemma sea_cont (θ:ℝ):Continuous fun ξ:E d=>max (θ-kin ξ) 0:=
  (continuous_const.sub kin_cont).max continuous_const
private lemma sea_int {θ:ℝ} (hθ:θ≤1):Ig fun ξ:E d=>max (θ-kin ξ) 0:=by
  refine (sea_cont θ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E d) 1) fun ξ hξ=>?_)
  rw [mem_closedBall_zero_iff]
  by_contra h
  refine Function.mem_support.1 hξ (max_eq_right ?_)
  have h1:1<‖ξ‖:=not_le.1 h
  have h2:1≤2*π*‖ξ‖:=by nlinarith [Real.pi_gt_three]
  have h3:1≤kin ξ:=one_le_pow₀ h2
  linarith
private def wt (θ:ℝ) (ξ K:E d):ℝ:=max (min (θ-kin ξ) (kin (ξ+K)-θ)) 0
private lemma wt_nonneg (θ:ℝ) (ξ K:E d):0≤wt θ ξ K:=le_max_right _ _
private lemma wt_cont (θ:ℝ):Continuous fun q:E d × E d=>wt θ q.1 q.2:=
  ((continuous_const.sub (kin_cont.comp continuous_fst)).min
    ((kin_cont.comp (continuous_fst.add continuous_snd)).sub continuous_const)).max continuous_const
private lemma surf_eq (θ:ℝ) (K:E d):surfKernel d θ K=∫ ξ,wt θ ξ K:=by
  refine icg fun ξ=>?_
  beta_reduce
  by_cases h:kin ξ<θ∧θ<kin (ξ+K)
  · rw [indicator_of_mem (show ξ∈{ξ:E d | kin ξ<θ∧θ<kin (ξ+K)} from h)]
    exact (max_eq_left (le_min (by linarith [h.1]) (by linarith [h.2]))).symm
  · rw [indicator_of_notMem (show ξ ∉ {ξ:E d | kin ξ<θ∧θ<kin (ξ+K)} from h)]
    refine (max_eq_right ?_).symm
    by_cases h1:kin ξ<θ
    · have h2:kin (ξ+K)≤θ:=not_lt.1 fun h2=>h ⟨h1,h2⟩
      exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
private lemma surf_nonneg (θ:ℝ) (K:E d):0≤ surfKernel d θ K:=by
  rw [surf_eq]
  exact integral_nonneg fun ξ=>wt_nonneg θ ξ K
private lemma surf_le {θ:ℝ} (hθ:θ≤1) (K:E d):surfKernel d θ K≤ seaEnergy d θ:=by
  rw [surf_eq]
  exact integral_mono_of_nonneg (ae_of_all _ fun ξ=>wt_nonneg θ ξ K) (sea_int hθ)
    (ae_of_all _ fun ξ=>max_le_max (min_le_left _ _) le_rfl)
private lemma surf_int {θ:ℝ} (hθ:θ≤1) {f:E d→ℝ} (hf:Ig f):
    Ig fun K=>surfKernel d θ K*f K:=by
  have hm:StronglyMeasurable fun K:E d=>∫ ξ,wt θ ξ K:=
    StronglyMeasurable.integral_prod_left (f:=fun ξ K:E d=>wt θ ξ K) (wt_cont θ).stronglyMeasurable
  have hs:(fun K:E d=>∫ ξ,wt θ ξ K)=surfKernel d θ:=funext fun K=>(surf_eq θ K).symm
  rw [hs] at hm
  refine hf.bdd_mul (c:=seaEnergy d θ) hm.aestronglyMeasurable (ae_of_all _ fun K=>?_)
  rw [Real.norm_of_nonneg (surf_nonneg θ K)]
  exact surf_le hθ K
private lemma weight_ineq {s t A B C:ℝ} (hB:0≤B) (hC:0≤C) (h:A≤2*B+2*C):
    max (min s t) 0*A≤2*max s 0*B+2*max t 0*C:=by
  have h0:0≤ max (min s t) 0:=le_max_right _ _
  have h1:max (min s t) 0≤ max s 0:=max_le_max (min_le_left _ _) le_rfl
  have h2:max (min s t) 0≤ max t 0:=max_le_max (min_le_right _ _) le_rfl
  nlinarith [mul_le_mul_of_nonneg_left h h0,mul_le_mul_of_nonneg_right h1 hB,mul_le_mul_of_nonneg_right h2 hC]
private lemma norm_ineq (a b:ℂ):‖a‖^2≤2*‖a-b‖^2+2*‖b‖^2:=by
  have h:=norm_add_le (a-b) b
  rw [sub_add_cancel] at h
  nlinarith [sq_nonneg (‖a-b‖-‖b‖),norm_nonneg a,norm_nonneg (a-b),norm_nonneg b]
private lemma point_ineq (θ:ℝ) (p k:E d):
    oR (wt θ p (k-p)*‖𝓕 𝟙[Ω] (k-p)‖^2)
      ≤oR sS θ p*oR (‖𝓕 𝟙[Ω] (k-p)-gm G k p‖^2)
        +oR tT θ k*oR (‖gm G k p‖^2):=by
  have h1:0≤ sS θ p:=mul_nonneg zero_le_two (le_max_right _ _)
  have h2:0≤tT θ k:=mul_nonneg zero_le_two (le_max_right _ _)
  rw [← ENNReal.ofReal_mul h1,← ENNReal.ofReal_mul h2,
    ← ENNReal.ofReal_add (mul_nonneg h1 (sq_nonneg _)) (mul_nonneg h2 (sq_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [wt,add_sub_cancel]
  exact weight_ineq (sq_nonneg _) (sq_nonneg _) (norm_ineq _ _)
private lemma md_cont (hG:IsBessel Ω G):Continuous (md G):=
  continuous_finsetSum _ fun l _=>(ft_cont (test_mem (hG.mem l)).1).norm.pow 2
private lemma gm_cont (hG:IsBessel Ω G):Continuous fun q:E d × E d=>gm G q.1 q.2:=
  continuous_finsetSum _ fun l _=>
    (Complex.continuous_conj.comp ((ft_cont (test_mem (hG.mem l)).1).comp continuous_snd)).mul
      ((ft_cont (test_mem (hG.mem l)).1).comp continuous_fst)
private lemma md_int (hG:IsBessel Ω G):Ig (md G)∧∫ p,md G p=∑ l,mass (G l):=by
  have h:=fun l=>mass_eq (test_mem (hG.mem l)).2.2
  refine ⟨integrable_finsetSum _ fun l _=>(h l).1,?_⟩
  exact (integral_finsetSum Finset.univ fun l _=>(h l).1).trans (SC fun l _=>(h l).2.symm)
private lemma kin_md_int (hG:IsBessel Ω G):
    Ig (fun p=>kin p*md G p)∧∫ p,kin p*md G p=∑ l,energy (G l):=by
  have h:=fun l=>energy_eq (test_mem (hG.mem l)).2.2
  have e:(fun p=>kin p*md G p)=fun p=>∑ l,kin p*‖𝓕 (G l) p‖^2:=
    funext fun p=>Finset.mul_sum _ _ _
  rw [e]
  refine ⟨integrable_finsetSum _ fun l _=>(h l).1,?_⟩
  exact (integral_finsetSum Finset.univ fun l _=>(h l).1).trans (SC fun l _=>(h l).2.symm)
private lemma total (hG:IsBessel Ω G) {θ:ℝ} (h0:0≤θ) (h1:θ≤1):
    Ig (fun p:E d=>sS θ p*(vR Ω-md G p))∧
    Ig (fun k:E d=>tT θ k*md G k)∧
    (∫ p:E d,sS θ p*(vR Ω-md G p))+∫ k:E d,tT θ k*md G k
      =2*(seaEnergy d θ*vR Ω-∑ l,(θ*mass (G l)-energy (G l))):=by
  have iS:=sea_int (d:=d) h1
  obtain ⟨iM,eM⟩:=md_int hG
  obtain ⟨iK,eK⟩:=kin_md_int hG
  have iSM:Ig fun p:E d=>max (θ-kin p) 0*md G p:=by
    refine iM.bdd_mul (c:=θ) (sea_cont θ).aestronglyMeasurable (ae_of_all _ fun p=>?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [kin_nonneg p]) h0
  have hx:∀ p:E d,max (kin p-θ) 0=max (θ-kin p) 0+(kin p-θ):=by
    intro p
    rcases le_total (kin p) θ with h | h
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
      ring
  have i1:Ig (fun p:E d=>sS θ p*(vR Ω-md G p)):=by
    refine ((iS.const_mul (2*vR Ω)).sub (iSM.const_mul 2)).congr (ae_of_all _ fun p=>?_)
    change 2*vR Ω*max (θ-kin p) 0-2*(max (θ-kin p) 0*md G p)=_
    ring
  have i3:Ig fun p:E d=>2*(kin p*md G p)-2*θ*md G p:=
    (iK.const_mul 2).sub (iM.const_mul (2*θ))
  have i2:Ig (fun k:E d=>tT θ k*md G k):=by
    refine ((iSM.const_mul 2).add i3).congr (ae_of_all _ fun p=>?_)
    change 2*(max (θ-kin p) 0*md G p)+(2*(kin p*md G p)-2*θ*md G p)
      =tT θ p*md G p
    rw [hx p]
    ring
  refine ⟨i1,i2,?_⟩
  have e:∀ p:E d,sS θ p*(vR Ω-md G p)+tT θ p*md G p
      =2*vR Ω*max (θ-kin p) 0+(2*(kin p*md G p)-2*θ*md G p):=by
    intro p
    rw [hx p]
    ring
  have hs:∫ p:E d,max (θ-kin p) 0=seaEnergy d θ:=rfl
  rw [← integral_add i1 i2,icg e,integral_add (iS.const_mul (2*vR Ω)) i3,
    integral_sub (iK.const_mul 2) (iM.const_mul (2*θ)),integral_const_mul,integral_const_mul,
    integral_const_mul,hs,eM,eK,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring
private lemma kernel_lint (hΩ:MeasurableSet Ω) (hvol:volume Ω≠⊤) (hG:IsBessel Ω G) {θ:ℝ}
    (h0:0≤θ) (h1:θ≤1):
    ∫⁻ K:E d,oR (surfKernel d θ K*‖𝓕 𝟙[Ω] K‖^2)
      ≤oR (2*(seaEnergy d θ*vR Ω-∑ l,(θ*mass (G l)-energy (G l)))):=by
  have cF:Continuous (𝓕 𝟙[Ω]):=ft_cont (ind_mem hΩ hvol).1
  obtain ⟨i1,i2,he⟩:=total hG h0 h1
  have n1:∀ p:E d,0≤ sS θ p:=fun p=>mul_nonneg zero_le_two (le_max_right _ _)
  have n2:∀ k:E d,0≤tT θ k:=fun k=>mul_nonneg zero_le_two (le_max_right _ _)
  have n3:∀ p:E d,0≤ sS θ p*(vR Ω-md G p):=fun p=>
    mul_nonneg (n1 p) (sub_nonneg.2 (hG.momentum_le hΩ hvol p))
  have n4:∀ k:E d,0≤tT θ k*md G k:=fun k=>
    mul_nonneg (n2 k) (Finset.sum_nonneg fun l _=>sq_nonneg _)
  have cm:=md_cont hG
  have cg:=gm_cont hG
  have m1:Measurable fun q:E d × E d=>oR (wt θ q.1 q.2*‖𝓕 𝟙[Ω] q.2‖^2):=
    (ENNReal.continuous_ofReal.comp ((wt_cont θ).mul ((cF.comp continuous_snd).norm.pow 2))).measurable
  have m2:Measurable fun p:E d=>oR (sS θ p*(vR Ω-md G p)):=
    (ENNReal.continuous_ofReal.comp
      ((continuous_const.mul (sea_cont θ)).mul (continuous_const.sub cm))).measurable
  have cT:Continuous fun k:E d=>tT θ k:=
    continuous_const.mul ((kin_cont.sub continuous_const).max continuous_const)
  have m3:Measurable fun q:E d × E d=>
      oR (tT θ q.2)*oR (‖gm G q.2 q.1‖^2):=
    (ENNReal.continuous_ofReal.comp (cT.comp continuous_snd)).measurable.mul
      (ENNReal.continuous_ofReal.comp ((cg.comp continuous_swap).norm.pow 2)).measurable
  have m4:∀ p:E d,Measurable fun k:E d=>oR (‖𝓕 𝟙[Ω] (k-p)-gm G k p‖^2):=fun p=>
    (ENNReal.continuous_ofReal.comp (((cF.comp (continuous_id.sub continuous_const)).sub
      (cg.comp (continuous_id.prodMk continuous_const))).norm.pow 2)).measurable
  have m5:∀ k:E d,Measurable fun p:E d=>oR (‖gm G k p‖^2):=fun k=>
    (ENNReal.continuous_ofReal.comp ((cg.comp (continuous_const.prodMk continuous_id)).norm.pow 2)).measurable
  calc ∫⁻ K:E d,oR (surfKernel d θ K*‖𝓕 𝟙[Ω] K‖^2)
      ≤∫⁻ K:E d,∫⁻ ξ:E d,oR (wt θ ξ K*‖𝓕 𝟙[Ω] K‖^2):=by
        refine lintegral_mono fun K=>?_
        beta_reduce
        rw [surf_eq,← integral_mul_const]
        exact ofReal_int_le fun ξ=>mul_nonneg (wt_nonneg θ ξ K) (sq_nonneg _)
    _=∫⁻ ξ:E d,∫⁻ K:E d,oR (wt θ ξ K*‖𝓕 𝟙[Ω] K‖^2):=
        (lintegral_lintegral_swap (f:=fun ξ K:E d=>oR (wt θ ξ K*‖𝓕 𝟙[Ω] K‖^2))
          m1.aemeasurable).symm
    _=∫⁻ p:E d,∫⁻ k:E d,oR (wt θ p (k-p)*‖𝓕 𝟙[Ω] (k-p)‖^2):=
        lintegral_congr fun p=>(lintegral_sub_right_eq_self
          (fun K:E d=>oR (wt θ p K*‖𝓕 𝟙[Ω] K‖^2)) p).symm
    _≤∫⁻ p:E d,(oR (sS θ p*(vR Ω-md G p))
          +∫⁻ k:E d,oR tT θ k*oR (‖gm G k p‖^2)):=by
        refine lintegral_mono fun p=>?_
        refine le_trans (lintegral_mono fun k=>point_ineq (G:=G) θ p k) ?_
        rw [lintegral_add_left ((m4 p).const_mul _),lintegral_const_mul _ (m4 p)]
        refine add_le_add ?_ le_rfl
        rw [ENNReal.ofReal_mul (n1 p)]
        exact mul_le_mul_right (lint_sub hΩ hvol hG p) _
    _=(∫⁻ p:E d,oR (sS θ p*(vR Ω-md G p)))
          +∫⁻ p:E d,∫⁻ k:E d,
            oR tT θ k*oR (‖gm G k p‖^2):=lintegral_add_left m2 _
    _=(∫⁻ p:E d,oR (sS θ p*(vR Ω-md G p)))
          +∫⁻ k:E d,∫⁻ p:E d,
            oR tT θ k*oR (‖gm G k p‖^2):=
        congrArg (_+·) (lintegral_lintegral_swap (f:=fun p k:E d=>
          oR tT θ k*oR (‖gm G k p‖^2)) m3.aemeasurable)
    _≤(∫⁻ p:E d,oR (sS θ p*(vR Ω-md G p)))
          +∫⁻ k:E d,oR (tT θ k*md G k):=by
        refine add_le_add le_rfl (lintegral_mono fun k=>?_)
        beta_reduce
        rw [lintegral_const_mul _ (m5 k),ENNReal.ofReal_mul (n2 k)]
        refine mul_le_mul_right ?_ _
        exact (le_of_eq (lintegral_congr fun p=>by rw [gm_symm k p])).trans (lint_gm hG k)
    _=_:=by
        rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ n3),
          ← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ n4),← he]
        exact (ENNReal.ofReal_add (integral_nonneg n3) (integral_nonneg n4)).symm
end Family

/-- The double integral estimate `∫ J_θ |hat 1_Ω|² ≤ 2 𝒳_θ(Γ,Ω)`. -/
theorem kernel_le_excess {Ω : Set (E d)} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {ι : Type} [Fintype ι]
    {G : ι → E d → ℂ} (hG : IsBessel Ω G) {θ : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) 1) :
    ∫ K : E d, surfKernel d θ K * ‖𝓕 (Ω.indicator (fun _ => (1 : ℂ))) K‖ ^ 2
      ≤ 2 * (seaEnergy d θ * volume.real Ω - ∑ l, (θ * mass (G l) - energy (G l))) := by
  have hn:0≤2*(seaEnergy d θ*vR Ω-∑ l,(θ*mass (G l)-energy (G l))):=
    mul_nonneg zero_le_two (sub_nonneg.2 (hG.trace_le hΩ hvol θ))
  have hi:=surf_int hθ.2 (symmDiff_fourier hΩ hvol 0).1
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun K=>mul_nonneg (surf_nonneg θ K) (sq_nonneg _)) hi.1]
  exact ENNReal.toReal_le_of_le_ofReal hn (kernel_lint hΩ hvol hG (by linarith [hθ.1]) hθ.2)
/-- Lemma 2.1 of the paper for finite families. -/
theorem surface_family (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ Icc (1 / 2 : ℝ) 1, ∀ Ω : Set (E d),
    MeasurableSet Ω → volume Ω ≠ ⊤ → ∀ (ι : Type) [Fintype ι] (G : ι → E d → ℂ), IsBessel Ω G →
    c * vExc Ω ≤ seaEnergy d θ * volume.real Ω - ∑ l, (θ * mass (G l) - energy (G l)) := by
  obtain ⟨a,ha,hJ⟩:=surfKernel_lower hd
  obtain ⟨C,hC,hV⟩:=vExc_le_fourier (d:=d)
  refine ⟨a/(2*C),by positivity,fun θ hθ Ω hΩ hvol ι _ G hG=>?_⟩
  have iF:=(symmDiff_fourier hΩ hvol 0).1
  have h1:=hV Ω hΩ hvol
  have h2:=kernel_le_excess hΩ hvol hG hθ
  have h3:a*∫ K:E d,min (kin K) 1*‖𝓕 𝟙[Ω] K‖^2≤∫ K:E d,surfKernel d θ K*‖𝓕 𝟙[Ω] K‖^2:=by
    rw [← integral_const_mul]
    refine integral_mono ((min_kin_int iF).const_mul a) (surf_int hθ.2 iF) fun K=>?_
    beta_reduce
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hJ θ hθ K) (sq_nonneg _)
  have h4:=mul_le_mul_of_nonneg_left h1 ha.le
  have h5:=mul_le_mul_of_nonneg_left (h3.trans h2) hC.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith
private lemma mass_one {N:ℕ} {v:Fin N→E d→ℂ}
    (h:∀ k l,ip (v k) (v l)=Set.indicator {k} (fun _=>1) l) (k:Fin N):mass (v k)=1:=by
  have h1:=h k k
  rw [indicator_of_mem (mem_singleton k),ip_self] at h1
  exact Complex.ofReal_eq_one.1 h1
private lemma mass_zero':mass (0:E d→ℂ)=0:=by simp [mass]
private lemma energy_zero':energy (0:E d→ℂ)=0:=by simp [energy,gradSq,pd,fderiv_zero]
private lemma riesz_bound {Ω:Set (E d)} (hΩ:IsOpen Ω) (hne:Ω.Nonempty) (hvol:volume Ω≠⊤) (hd:1≤d)
    {c θ:ℝ} (hθ:θ≤1) (hc:∀ (ι:Type) [Fintype ι] (G:ι→E d→ℂ),IsBessel Ω G→
      c*vExc Ω≤ seaEnergy d θ*vR Ω-∑ l,(θ*mass (G l)-energy (G l))):
    c*vExc Ω≤ seaEnergy d θ*vR Ω-rieszMean 1 Ω θ:=by
  classical
  refine le_of_forall_pos_le_add fun ε hε=>?_
  obtain ⟨N,v,hv,ho,hr⟩:=exists_nearly_optimal hd hΩ hne hvol 1 hε
  have hB:=isBessel_of_orthonormal hv ho
  let w:Fin N→E d→ℂ:=fun k=>if energy (v k)<θ then v k else 0
  have w1:∀ k,energy (v k)<θ→w k=v k:=fun k h=>by simp [w,h]
  have w2:∀ k,¬ energy (v k)<θ→w k=0:=fun k h=>by simp [w,h]
  have hW:IsBessel Ω w:=by
    refine ⟨fun k=>?_,fun h hh=>(Finset.sum_le_sum fun k _=>?_).trans (hB.bessel h hh)⟩
    · by_cases hk:energy (v k)<θ
      · rw [w1 k hk]
        exact hv k
      · rw [w2 k hk]
        exact Submodule.zero_mem _
    · by_cases hk:energy (v k)<θ
      · rw [w1 k hk]
      · have h0:ip (0:E d→ℂ) h=0:=by simp [ip]
        rw [w2 k hk,h0,norm_zero,zero_pow two_ne_zero]
        exact sq_nonneg _
  have hs:∑ k,(θ*mass (w k)-energy (w k))=∑ k,max (θ-energy (v k)) 0:=by
    refine SC fun k _=>?_
    by_cases hk:energy (v k)<θ
    · rw [w1 k hk,mass_one ho k,mul_one,max_eq_left (by linarith)]
    · rw [w2 k hk,mass_zero',energy_zero',mul_zero,sub_zero,max_eq_right (by linarith)]
  have h1:=hc (Fin N) w hW
  have h2:=hr θ hθ
  rw [hs] at h1
  linarith
/-- Lemma 2.1 of the paper for `𝒳_γ`. -/
theorem excess_ge_vExc {γ : ℝ} (hd : 1 ≤ d) (hγ : 1 ≤ γ) : ∃ c : ℝ, 0 < c ∧ ∀ Ω : Set (E d), IsOpen Ω →
    Ω.Nonempty → volume Ω ≠ ⊤ → c * vExc Ω ≤ excess γ Ω := by
  obtain ⟨c,hc,hS⟩:=surface_family hd
  haveI:=isFiniteMeasure_rieszMeasure hγ
  refine ⟨(rieszMeasure γ).real (Icc (1/2) 1)*c,mul_pos (rieszMeasure_upper_pos hγ) hc,
    fun Ω hΩ hne hvol=>?_⟩
  obtain ⟨hi,he⟩:=excess_eq hd hγ hΩ hne hvol
  have h1:∫ θ,(Icc (1/2:ℝ) 1).indicator (fun _=>c*vExc Ω) θ ∂(rieszMeasure γ)
      =(rieszMeasure γ).real (Icc (1/2) 1)*c*vExc Ω:=by
    rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,mul_assoc]
  rw [he,← h1]
  refine integral_mono ((integrable_const _).indicator measurableSet_Icc) hi fun θ=>?_
  beta_reduce
  by_cases hθ:θ∈Icc (1/2:ℝ) 1
  · rw [indicator_of_mem hθ]
    exact riesz_bound hΩ hne hvol hd hθ.2 fun ι _ G hG=>hS θ hθ Ω hΩ.measurableSet hvol ι G hG
  · rw [indicator_of_notMem hθ]
    exact sub_nonneg.2 (rieszMean_one_le hd hΩ hne hvol θ)

end OptimalBalls

end
