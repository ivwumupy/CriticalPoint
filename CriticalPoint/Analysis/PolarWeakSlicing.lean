module

public import CriticalPoint.Analysis.PolarWeakDerivative
public import CriticalPoint.Analysis.WeakVerticalSlicing
public import CriticalPoint.Analysis.PeriodicWeakDerivative
public import CriticalPoint.Analysis.PeriodicRotation
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic circle rotations from the actual planar weak projection system

The principal theorem takes L1 planar fields `a`, `b`, `G`, the almost-everywhere
unit constraint `a² + b² = 1`, and the genuine compact-test equations saying that
their weak gradients are `2*b • (I*G)` and `-(2*a) • (I*G)`. For every center and
contained disk, almost every positive radius has absolutely continuous circle
representatives of the original `a,b`, matching endpoint traces, unit initial
value, and the rotation ODE with literal radial coefficient
`q(t) = r * inner ℝ (G(circleMap c r t)) (exp(t*I))`. No angular derivative,
periodic trace, circle regularity, or circle ODE is assumed. Only L1 data are
needed; the source applies this with `G` the actual weak gradient of `w`.

The proved polar weak-gradient transport supplies actual weak angular derivatives
on annular rectangles. Joint weak vertical slicing gives a single original-data
primitive representation; Fubini then supplies interval primitives on almost
every radius. Work on the overlap `(-1,2*pi+1)`: periodicity of the actual circle
map makes the continuous recovered endpoint traces agree. Transfer the unit
constraint and derivative equations through the original-data AE equalities,
using continuity for the initial norm. A countable exhaustion by positive inner
radii removes the annular restriction. A scalar companion gives the circular AC
representative of `w`, and the existing periodic rotation theorem quantizes the
actual radial flux in `pi * Z`.

Source: Gu–Yau, `critical-points.pdf`, Section 5, Proposition 5.2 and Theorem 5.3,
pp. 16–18 (paper extraction lines 742–802). The scalar companion also supplies
the circle regularity of `w` used in Theorem 5.4. Coordinate construction and
transport of the original surface weak PDE to this planar system are separate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter Function
open scoped Topology

namespace CriticalPoint

private theorem slicing_endpoints
    {T ε : ℝ} {f F : ℝ → ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hperiod : Function.Periodic f T)
    (hF : ContinuousOn F (Ioo (-ε) (T + ε)))
    (hFeq : F =ᵐ[volume.restrict (Ioo (-ε) (T + ε))] f) :
    F T = F 0 := by
  have hsub : Ioo (-ε) ε ⊆ Ioo (-ε) (T + ε) := by
    intro t ht
    exact ⟨ht.1, ht.2.trans (by linarith)⟩
  have hmaps : MapsTo (fun t : ℝ ↦ t + T) (Ioo (-ε) ε) (Ioo (-ε) (T + ε)) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hbase : F =ᵐ[volume.restrict (Ioo (-ε) ε)] f :=
    ae_restrict_of_ae_restrict_of_subset hsub hFeq
  have hshift : (fun t ↦ F (t + T)) =ᵐ[volume.restrict (Ioo (-ε) ε)]
      (fun t ↦ f (t + T)) :=
    ((measurePreserving_add_right volume T).quasiMeasurePreserving.restrict hmaps).ae_eq_comp hFeq
  have hperiodAE : (fun t ↦ f (t + T)) =ᵐ[volume.restrict (Ioo (-ε) ε)] f :=
    Eventually.of_forall hperiod
  have heq : (fun t ↦ F (t + T)) =ᵐ[volume.restrict (Ioo (-ε) ε)] F :=
    hshift.trans (hperiodAE.trans hbase.symm)
  have hshiftCont : ContinuousOn (fun t ↦ F (t + T)) (Ioo (-ε) ε) :=
    hF.comp (continuous_id.add continuous_const).continuousOn hmaps
  have hpoint := Measure.eqOn_Ioo_of_ae_eq volume heq hshiftCont (hF.mono hsub)
  simpa only [zero_add] using
    hpoint (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩)

private theorem slicing_periodic_primitive
    {T ε : ℝ} {f g : ℝ → ℝ} {c : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hg : IntegrableOn g (Ioo (-ε) (T + ε)) volume)
    (hperiod : Function.Periodic f T)
    (hrep : f =ᵐ[volume.restrict (Ioo (-ε) (T + ε))]
      (fun t ↦ c + ∫ s in (-ε)..t, g s)) :
    ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F 0 T ∧
      F =ᵐ[volume.restrict (Ioo 0 T)] f ∧
      (∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt F (g t) t) ∧ F T = F 0 := by
  have hwide : -ε < T + ε := by linarith
  have hgi : IntervalIntegrable g volume (-ε) (T + ε) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hwide.le).mpr hg
  let P : ℝ → ℝ := fun t ↦ ∫ s in (-ε)..t, g s
  let F : ℝ → ℝ := fun t ↦ c + P t
  have hP : AbsolutelyContinuousOnInterval P (-ε) (T + ε) :=
    hgi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) (-ε) (T + ε) :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ ↦ c)).contDiffOn.absolutelyContinuousOnInterval
  have hF : AbsolutelyContinuousOnInterval F (-ε) (T + ε) := hc.fun_add hP
  have hFd : ∀ᵐ t, t ∈ uIcc (-ε) (T + ε) → HasDerivAt F (g t) t := by
    filter_upwards [hgi.ae_hasDerivAt_integral] with t ht hmem
    exact (ht hmem (-ε) (by simp)).const_add c
  have hclosed : uIcc 0 T ⊆ uIcc (-ε) (T + ε) := by
    rw [uIcc_of_le hT.le, uIcc_of_le hwide.le]
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hopen : Ioo 0 T ⊆ Ioo (-ε) (T + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn F (Icc (-ε) (T + ε)) := by
    simpa only [uIcc_of_le hwide.le] using hF.continuousOn
  have heq : F =ᵐ[volume.restrict (Ioo (-ε) (T + ε))] f := hrep.symm
  refine ⟨F, hF.mono hclosed, ae_restrict_of_ae_restrict_of_subset hopen heq, ?_, ?_⟩
  · filter_upwards [hFd] with t ht hmem
    exact ht (hclosed hmem)
  · exact slicing_endpoints hT hε hperiod (hcont.mono Ioo_subset_Icc_self) heq

private theorem slicing_rectangle
    {A B T ε : ℝ} (hAB : A < B) (hT : 0 < T) (hε : 0 < ε)
    {w g : ℝ × ℝ → ℝ}
    (hw : IntegrableOn w (Ioo A B ×ˢ Ioo (-ε) (T + ε)) volume)
    (hg : IntegrableOn g (Ioo A B ×ˢ Ioo (-ε) (T + ε)) volume)
    (hperiod : ∀ r, Function.Periodic (fun t ↦ w (r,t)) T)
    (hweak : ∀ Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo (-ε) (T + ε), isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ p in Ioo A B ×ˢ Ioo (-ε) (T + ε),
        w p * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
        -(∫ p in Ioo A B ×ˢ Ioo (-ε) (T + ε), g p * Ψ p)) :
    ∀ᵐ r ∂volume.restrict (Ioo A B), ∃ F : ℝ → ℝ,
      AbsolutelyContinuousOnInterval F 0 T ∧
      F =ᵐ[volume.restrict (Ioo 0 T)] (fun t ↦ w (r,t)) ∧
      (∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt F (g (r,t)) t) ∧ F T = F 0 := by
  have hwide : -ε < T + ε := by linarith
  obtain ⟨c, _, heq⟩ :=
    exists_ae_eq_verticalPrimitive_of_weak_vertical_derivative hAB hwide hw hg hweak
  have heqprod : w =ᵐ[(volume.restrict (Ioo A B)).prod
      (volume.restrict (Ioo (-ε) (T + ε)))]
      (fun p ↦ c p.1 + weakVerticalPrimitive (-ε) g p) := by
    simpa only [Measure.prod_restrict, Measure.volume_eq_prod] using heq
  have hgprod : Integrable g ((volume.restrict (Ioo A B)).prod
      (volume.restrict (Ioo (-ε) (T + ε)))) := by
    simpa only [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hg
  filter_upwards [MeasureTheory.Measure.ae_ae_of_ae_prod heqprod, hgprod.prod_right_ae] with r hr hgr
  exact slicing_periodic_primitive (c := c r) hT hε hgr (hperiod r) hr

private theorem slicing_coupled_rectangle
    {A B T ε : ℝ} (hAB : A < B) (hT : 0 < T) (hε : 0 < ε)
    {w v g h q : ℝ × ℝ → ℝ}
    (hw : IntegrableOn w (Ioo A B ×ˢ Ioo (-ε) (T + ε)) volume)
    (hv : IntegrableOn v (Ioo A B ×ˢ Ioo (-ε) (T + ε)) volume)
    (hg : IntegrableOn g (Ioo A B ×ˢ Ioo (-ε) (T + ε)) volume)
    (hh : IntegrableOn h (Ioo A B ×ˢ Ioo (-ε) (T + ε)) volume)
    (hq : IntegrableOn q (Ioo A B ×ˢ Ioo (-ε) (T + ε)) volume)
    (hperiodw : ∀ r, Function.Periodic (fun t ↦ w (r,t)) T)
    (hperiodv : ∀ r, Function.Periodic (fun t ↦ v (r,t)) T)
    (hweakw : ∀ Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo (-ε) (T + ε), isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ p in Ioo A B ×ˢ Ioo (-ε) (T + ε),
        w p * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
        -(∫ p in Ioo A B ×ˢ Ioo (-ε) (T + ε), g p * Ψ p))
    (hweakv : ∀ Ψ : TestFunction
      (⟨Ioo A B ×ˢ Ioo (-ε) (T + ε), isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ p in Ioo A B ×ˢ Ioo (-ε) (T + ε),
        v p * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
        -(∫ p in Ioo A B ×ˢ Ioo (-ε) (T + ε), h p * Ψ p))
    (hunit : ∀ᵐ p ∂volume.restrict (Ioo A B ×ˢ Ioo (-ε) (T + ε)),
      w p ^ 2 + v p ^ 2 = 1)
    (hode : ∀ᵐ p ∂volume.restrict (Ioo A B ×ˢ Ioo (-ε) (T + ε)),
      g p = 2 * q p * v p ∧ h p = -(2 * q p * w p)) :
    ∀ᵐ r ∂volume.restrict (Ioo A B), ∃ a b : ℝ → ℝ,
      AbsolutelyContinuousOnInterval a 0 T ∧
      AbsolutelyContinuousOnInterval b 0 T ∧
      a =ᵐ[volume.restrict (Ioo 0 T)] (fun t ↦ w (r,t)) ∧
      b =ᵐ[volume.restrict (Ioo 0 T)] (fun t ↦ v (r,t)) ∧
      a T = a 0 ∧ b T = b 0 ∧ a 0 ^ 2 + b 0 ^ 2 = 1 ∧
      IntervalIntegrable (fun t ↦ q (r,t)) volume 0 T ∧
      (∀ᵐ t, t ∈ uIcc 0 T →
        HasDerivAt a ((2 * q (r,t)) * b t) t ∧
        HasDerivAt b (-((2 * q (r,t)) * a t)) t) := by
  have has := slicing_rectangle hAB hT hε hw hg hperiodw hweakw
  have hbs := slicing_rectangle hAB hT hε hv hh hperiodv hweakv
  have hqprod : Integrable q ((volume.restrict (Ioo A B)).prod
      (volume.restrict (Ioo (-ε) (T + ε)))) := by
    simpa only [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hq
  have huprod : ∀ᵐ p ∂(volume.restrict (Ioo A B)).prod
      (volume.restrict (Ioo (-ε) (T + ε))), w p ^ 2 + v p ^ 2 = 1 := by
    simpa only [Measure.prod_restrict, Measure.volume_eq_prod] using hunit
  have hoprod : ∀ᵐ p ∂(volume.restrict (Ioo A B)).prod
      (volume.restrict (Ioo (-ε) (T + ε))),
      g p = 2 * q p * v p ∧ h p = -(2 * q p * w p) := by
    simpa only [Measure.prod_restrict, Measure.volume_eq_prod] using hode
  filter_upwards [has, hbs, hqprod.prod_right_ae,
    Measure.ae_ae_of_ae_prod huprod, Measure.ae_ae_of_ae_prod hoprod] with r hrA hrB hqr hur hor
  obtain ⟨a, ha, hae, had, haT⟩ := hrA
  obtain ⟨b, hb, hbe, hbd, hbT⟩ := hrB
  have hsub : Ioo 0 T ⊆ Ioo (-ε) (T + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hu : ∀ᵐ t ∂volume.restrict (Ioo 0 T), a t ^ 2 + b t ^ 2 = 1 := by
    filter_upwards [hae, hbe, ae_restrict_of_ae_restrict_of_subset hsub hur] with t hta htb htu
    simpa only [hta, htb] using htu
  have hacont : ContinuousOn a (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using ha.continuousOn
  have hbcont : ContinuousOn b (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hb.continuousOn
  have hunit0 : a 0 ^ 2 + b 0 ^ 2 = 1 := by
    rw [restrict_Ioo_eq_restrict_Icc] at hu
    exact Measure.eqOn_Icc_of_ae_eq volume hT.ne hu
      ((hacont.pow 2).add (hbcont.pow 2)) continuousOn_const ⟨le_rfl, hT.le⟩
  have hqr' : IntegrableOn (fun t ↦ q (r,t)) (Ioo (-ε) (T + ε)) volume := hqr
  have hq0 : IntervalIntegrable (fun t ↦ q (r,t)) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hqr'.mono_set hsub)
  have ho : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      g (r,t) = 2 * q (r,t) * b t ∧ h (r,t) = -(2 * q (r,t) * a t) := by
    filter_upwards [hae, hbe, ae_restrict_of_ae_restrict_of_subset hsub hor] with t hta htb hto
    simpa only [hta, htb] using hto
  rw [restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Icc] at ho
  refine ⟨a, b, ha, hb, hae, hbe, haT, hbT, hunit0, hq0, ?_⟩
  filter_upwards [had, hbd, ho] with t htA htB htO hmem
  have hmem' : t ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using hmem
  rw [← (htO hmem').1, ← (htO hmem').2]
  exact ⟨htA hmem, htB hmem⟩



private theorem slicing_tangent (z e : ℂ) (r b : ℝ) :
    inner ℝ ((2*b) • (Complex.I*z)) (r • (Complex.I*e)) =
      2 * (r * inner ℝ z e) * b := by
  rw [real_inner_smul_left, real_inner_smul_right]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add, Complex.conj_re, Complex.conj_im]
  ring

private theorem slicing_tangent_neg (z e : ℂ) (r a : ℝ) :
    inner ℝ (-(2*a) • (Complex.I*z)) (r • (Complex.I*e)) =
      -(2 * (r * inner ℝ z e) * a) := by
  rw [real_inner_smul_left, real_inner_smul_right]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add, Complex.conj_re, Complex.conj_im]
  ring

private theorem slicing_radial_integrable {A B C D : ℝ} {G : ℝ × ℝ → ℂ}
    (hG : IntegrableOn G (Ioo A B ×ˢ Ioo C D) volume) :
    IntegrableOn (fun p ↦ p.1 * inner ℝ (G p) (Complex.exp (p.2 * Complex.I)))
      (Ioo A B ×ˢ Ioo C D) volume := by
  have hGr : IntegrableOn (fun p ↦ (G p).re) (Ioo A B ×ˢ Ioo C D) volume :=
    Complex.reCLM.integrable_comp hG
  have hGi : IntegrableOn (fun p ↦ (G p).im) (Ioo A B ×ˢ Ioo C D) volume :=
    Complex.imCLM.integrable_comp hG
  have hRe : IntegrableOn (fun p ↦ (G p).re * (p.1 * Real.cos p.2))
      (Ioo A B ×ˢ Ioo C D) volume := by
    apply hGr.mul_continuousOn_of_subset
      (show Continuous (fun p : ℝ × ℝ ↦ p.1 * Real.cos p.2) from by fun_prop).continuousOn
      (measurableSet_Ioo.prod measurableSet_Ioo) (isCompact_Icc.prod isCompact_Icc)
    exact fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hIm : IntegrableOn (fun p ↦ (G p).im * (p.1 * Real.sin p.2))
      (Ioo A B ×ˢ Ioo C D) volume := by
    apply hGi.mul_continuousOn_of_subset
      (show Continuous (fun p : ℝ × ℝ ↦ p.1 * Real.sin p.2) from by fun_prop).continuousOn
      (measurableSet_Ioo.prod measurableSet_Ioo) (isCompact_Icc.prod isCompact_Icc)
    exact fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  convert hRe.add hIm using 1
  funext p
  simp only [Pi.add_apply]
  simp only [Complex.inner, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.conj_re, Complex.conj_im]
  ring



private theorem slicing_ae_exhaustion {R : ℝ} {P : ℝ → Prop}
    (h : ∀ A : ℝ, 0 < A → A < R → ∀ᵐ r ∂volume.restrict (Ioo A R), P r) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), P r := by
  have hseq : ∀ n : ℕ, ∀ᵐ r ∂(volume : Measure ℝ),
      r ∈ Ioo (1 / (n + 1 : ℝ)) R → P r := by
    intro n
    by_cases hn : 1 / (n + 1 : ℝ) < R
    · exact (ae_restrict_iff' measurableSet_Ioo).mp
        (h _ (one_div_pos.mpr (by positivity)) hn)
    · exact Eventually.of_forall (fun r hr ↦ (hn (hr.1.trans hr.2)).elim)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr hseq] with r hr hrmem
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hrmem.1
  exact hr n ⟨hn, hrmem.2⟩


private theorem slicing_circle_annulus
    {A R : ℝ} (hAR : A < R)
    {c : ℂ} {a b : ℂ → ℝ} {Ga Gb G : ℂ → ℂ}
    (hpa : IntegrableOn (fun p ↦ a (circleMap c p.1 p.2))
      (Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1)) volume)
    (hpb : IntegrableOn (fun p ↦ b (circleMap c p.1 p.2))
      (Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1)) volume)
    (hga : IntegrableOn (fun p ↦ inner ℝ (Ga (circleMap c p.1 p.2))
        (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))))
      (Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1)) volume)
    (hgb : IntegrableOn (fun p ↦ inner ℝ (Gb (circleMap c p.1 p.2))
        (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))))
      (Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1)) volume)
    (hpg : IntegrableOn (fun p ↦ G (circleMap c p.1 p.2))
      (Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1)) volume)
    (hweak_a : ∀ Ψ : TestFunction
      (⟨Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1), isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ p in Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1),
        a (circleMap c p.1 p.2) * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
        -(∫ p in Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1),
          inner ℝ (Ga (circleMap c p.1 p.2))
            (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))) * Ψ p))
    (hweak_b : ∀ Ψ : TestFunction
      (⟨Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1), isOpen_Ioo.prod isOpen_Ioo⟩ :
        TopologicalSpace.Opens (ℝ × ℝ)) ℝ ⊤,
      (∫ p in Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1),
        b (circleMap c p.1 p.2) * fderiv ℝ (Ψ : ℝ × ℝ → ℝ) p (0, 1)) =
        -(∫ p in Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1),
          inner ℝ (Gb (circleMap c p.1 p.2))
            (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))) * Ψ p))
    (hunit : ∀ᵐ p ∂volume.restrict (Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1)),
      a (circleMap c p.1 p.2) ^ 2 + b (circleMap c p.1 p.2) ^ 2 = 1)
    (hGa : ∀ᵐ p ∂volume.restrict (Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1)),
      Ga (circleMap c p.1 p.2) =
        (2*b (circleMap c p.1 p.2)) • (Complex.I * G (circleMap c p.1 p.2)))
    (hGb : ∀ᵐ p ∂volume.restrict (Ioo A R ×ˢ Ioo (-1) (2 * Real.pi + 1)),
      Gb (circleMap c p.1 p.2) =
        -(2*a (circleMap c p.1 p.2)) • (Complex.I * G (circleMap c p.1 p.2))) :
    ∀ᵐ r ∂volume.restrict (Ioo A R), ∃ α β : ℝ → ℝ,
      AbsolutelyContinuousOnInterval α 0 (2 * Real.pi) ∧
      AbsolutelyContinuousOnInterval β 0 (2 * Real.pi) ∧
      α =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] (fun t ↦ a (circleMap c r t)) ∧
      β =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] (fun t ↦ b (circleMap c r t)) ∧
      α (2 * Real.pi) = α 0 ∧ β (2 * Real.pi) = β 0 ∧ α 0 ^ 2 + β 0 ^ 2 = 1 ∧
      IntervalIntegrable (fun t ↦ r * inner ℝ (G (circleMap c r t))
        (Complex.exp (t * Complex.I))) volume 0 (2 * Real.pi) ∧
      (∀ᵐ t, t ∈ uIcc 0 (2 * Real.pi) →
        HasDerivAt α ((2 * (r * inner ℝ (G (circleMap c r t))
          (Complex.exp (t * Complex.I)))) * β t) t ∧
        HasDerivAt β (-((2 * (r * inner ℝ (G (circleMap c r t))
          (Complex.exp (t * Complex.I)))) * α t)) t) := by
  refine slicing_coupled_rectangle (T := 2 * Real.pi) (ε := 1) hAR
    (mul_pos (by norm_num) Real.pi_pos) (by norm_num)
    hpa hpb hga hgb (slicing_radial_integrable hpg) ?_ ?_ hweak_a hweak_b hunit ?_
  · intro r t
    change a (circleMap c r (t + 2 * Real.pi)) = a (circleMap c r t)
    rw [periodic_circleMap c r t]
  · intro r t
    change b (circleMap c r (t + 2 * Real.pi)) = b (circleMap c r t)
    rw [periodic_circleMap c r t]
  · filter_upwards [hGa, hGb] with p hA hB
    rw [hA, hB]
    exact ⟨slicing_tangent _ _ _ _, slicing_tangent_neg _ _ _ _⟩


private theorem slicing_integrable_derivatives
    {Ω : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {G : ℂ → ℂ}
    (ha : IntegrableOn a (Ω : Set ℂ) volume)
    (hb : IntegrableOn b (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hunit : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ), a z ^ 2 + b z ^ 2 = 1) :
    IntegrableOn (fun z ↦ (2 * b z) • (Complex.I * G z)) (Ω : Set ℂ) volume ∧
    IntegrableOn (fun z ↦ -(2 * a z) • (Complex.I * G z)) (Ω : Set ℂ) volume := by
  have hatop : MemLp a ⊤ (volume.restrict (Ω : Set ℂ)) := by
    apply memLp_top_of_bound ha.aestronglyMeasurable 1
    filter_upwards [hunit] with z hz
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (a z), sq_nonneg (b z)]
  have hbtop : MemLp b ⊤ (volume.restrict (Ω : Set ℂ)) := by
    apply memLp_top_of_bound hb.aestronglyMeasurable 1
    filter_upwards [hunit] with z hz
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (a z), sq_nonneg (b z)]
  have hIG : Integrable (fun z ↦ Complex.I * G z) (volume.restrict (Ω : Set ℂ)) :=
    hG.const_mul Complex.I
  exact ⟨hIG.smul_of_top_right (hbtop.const_mul 2),
    hIG.smul_of_top_right ((hatop.const_mul 2).neg)⟩


/-- The genuine weak planar projection system gives closed AC unit rotations
on almost every circle about every center. The coefficient is the actual radial
pairing with `G`, rather than prescribed circle data. -/
theorem ae_exists_periodic_rotation_of_weak_projection_system
    {Ω : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {G : ℂ → ℂ}
    {c : ℂ} {R : ℝ}
    (ha : IntegrableOn a (Ω : Set ℂ) volume)
    (hb : IntegrableOn b (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hunit : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ), a z ^ 2 + b z ^ 2 = 1)
    (hgrad_a : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgrad_b : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    (hball : Metric.ball c R ⊆ (Ω : Set ℂ)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∃ α β : ℝ → ℝ,
      AbsolutelyContinuousOnInterval α 0 (2 * Real.pi) ∧
      AbsolutelyContinuousOnInterval β 0 (2 * Real.pi) ∧
      α =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] (fun t ↦ a (circleMap c r t)) ∧
      β =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] (fun t ↦ b (circleMap c r t)) ∧
      α (2 * Real.pi) = α 0 ∧ β (2 * Real.pi) = β 0 ∧ α 0 ^ 2 + β 0 ^ 2 = 1 ∧
      IntervalIntegrable (fun t ↦ r * inner ℝ (G (circleMap c r t))
        (Complex.exp (t * Complex.I))) volume 0 (2 * Real.pi) ∧
      (∀ᵐ t, t ∈ uIcc 0 (2 * Real.pi) →
        HasDerivAt α ((2 * (r * inner ℝ (G (circleMap c r t))
          (Complex.exp (t * Complex.I)))) * β t) t ∧
        HasDerivAt β (-((2 * (r * inner ℝ (G (circleMap c r t))
          (Complex.exp (t * Complex.I)))) * α t)) t) := by
  obtain ⟨hGa, hGb⟩ := slicing_integrable_derivatives ha hb hG hunit
  apply slicing_ae_exhaustion
  intro A hA hAR
  obtain ⟨hpa, hpGa, hwa⟩ :=
    integrable_weak_angular_derivative_of_weak_gradient ha hGa hgrad_a c hA hball
  obtain ⟨hpb, hpGb, hwb⟩ :=
    integrable_weak_angular_derivative_of_weak_gradient hb hGb hgrad_b c hA hball
  exact slicing_circle_annulus (a := a) (b := b) (G := G)
    (Ga := fun z ↦ (2*b z) • (Complex.I * G z))
    (Gb := fun z ↦ -(2*a z) • (Complex.I * G z))
    hAR hpa hpb hpGa hpGb (integrableOn_comp_circleMap hG c hA hball) hwa hwb
    (ae_comp_circleMap hunit c hA hball) (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun _ ↦ rfl)

/-- An actual planar weak gradient gives an AC representative of almost every
circular scalar slice, with matching endpoint traces and the true tangent derivative. -/
theorem ae_exists_periodic_ac_circle_representative_of_weak_gradient
    {Ω : TopologicalSpace.Opens ℂ} {w : ℂ → ℝ} {G : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hw : IntegrableOn w (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hgrad : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), w x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (G x) v * ψ x))
    (hball : Metric.ball c R ⊆ (Ω : Set ℂ)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∃ W : ℝ → ℝ,
      AbsolutelyContinuousOnInterval W 0 (2 * Real.pi) ∧
      W =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi))] (fun t ↦ w (circleMap c r t)) ∧
      (∀ᵐ t, t ∈ uIcc 0 (2 * Real.pi) → HasDerivAt W
        (inner ℝ (G (circleMap c r t))
          (r • (Complex.I * Complex.exp (t * Complex.I)))) t) ∧
      W (2 * Real.pi) = W 0 ∧
      IntervalIntegrable (fun t ↦ inner ℝ (G (circleMap c r t))
        (r • (Complex.I * Complex.exp (t * Complex.I)))) volume 0 (2 * Real.pi) := by
  apply slicing_ae_exhaustion
  intro A hA hAR
  obtain ⟨hpa, hga, hwa⟩ :=
    integrable_weak_angular_derivative_of_weak_gradient hw hG hgrad c hA hball
  have hp : ∀ r, Function.Periodic (fun t ↦ w (circleMap c (r,t).1 (r,t).2))
      (2 * Real.pi) := by
    intro r t
    change w (circleMap c r (t + 2 * Real.pi)) = w (circleMap c r t)
    rw [periodic_circleMap c r t]
  have hs := slicing_rectangle (T := 2 * Real.pi) (ε := 1) hAR
    (mul_pos (by norm_num) Real.pi_pos) (by norm_num) hpa hga hp hwa
  have hgp : Integrable (fun p ↦ inner ℝ (G (circleMap c p.1 p.2))
        (p.1 • (Complex.I * Complex.exp (p.2 * Complex.I))))
      ((volume.restrict (Ioo A R)).prod
        (volume.restrict (Ioo (-1) (2 * Real.pi + 1)))) := by
    simpa only [IntegrableOn, Measure.prod_restrict, Measure.volume_eq_prod] using hga
  filter_upwards [hs, hgp.prod_right_ae] with r hr hg
  obtain ⟨W, hW, heq, hd, hp⟩ := hr
  refine ⟨W, hW, heq, hd, hp, ?_⟩
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity)).mpr
  have hgr : IntegrableOn (fun t ↦ inner ℝ (G (circleMap c r t))
        (r • (Complex.I * Complex.exp (t * Complex.I))))
      (Ioo (-1) (2 * Real.pi + 1)) volume := hg
  apply hgr.mono_set
  intro t ht
  constructor <;> linarith [ht.1, ht.2]

/-- The actual circular radial flux of the planar weak projection system is
an integer multiple of pi for almost every radius about every center. -/
theorem ae_circle_flux_quantized_of_weak_projection_system
    {Ω : TopologicalSpace.Opens ℂ} {a b : ℂ → ℝ} {G : ℂ → ℂ}
    {c : ℂ} {R : ℝ}
    (ha : IntegrableOn a (Ω : Set ℂ) volume)
    (hb : IntegrableOn b (Ω : Set ℂ) volume)
    (hG : IntegrableOn G (Ω : Set ℂ) volume)
    (hunit : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ), a z ^ 2 + b z ^ 2 = 1)
    (hgrad_a : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), a x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ ((2*b x) • (Complex.I * G x)) v * ψ x))
    (hgrad_b : ∀ (v : ℂ) (ψ : TestFunction Ω ℝ ⊤),
      (∫ x in (Ω : Set ℂ), b x * fderiv ℝ (ψ : ℂ → ℝ) x v) =
        -(∫ x in (Ω : Set ℂ), inner ℝ (-(2*a x) • (Complex.I * G x)) v * ψ x))
    (hball : Metric.ball c R ⊆ (Ω : Set ℂ)) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 R), ∃ k : ℤ,
      (∫ t in 0..(2 * Real.pi), r * inner ℝ (G (circleMap c r t))
        (Complex.exp (t * Complex.I))) = (k : ℝ) * Real.pi := by
  filter_upwards [ae_exists_periodic_rotation_of_weak_projection_system
    ha hb hG hunit hgrad_a hgrad_b hball] with r hr
  obtain ⟨α, β, hα, hβ, _, _, hαT, hβT, hu, hq, hode⟩ := hr
  obtain ⟨k, hk⟩ := periodic_rotation_integral_quantized hα hβ
    (hq.const_mul 2) hαT hβT hu hode
  rw [intervalIntegral.integral_const_mul] at hk
  exact ⟨k, by linarith⟩



end CriticalPoint
