module

public import CriticalPoint.Analysis.WeakDerivativeInterval
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Periodic AC traces from weak derivatives on a genuine overlap

Let T and ε be positive. Actual L1 data f,g satisfy the weak-derivative identity
on (-ε,T+ε), and the original function f is T-periodic. Recover an AC
representative on [0,T] with the prescribed a.e. derivative and matching endpoint
traces. No AC representative, trace equality, or periodicity of g is assumed.

First use the proved interval weak-derivative recovery on the larger interval.
Lebesgue translation preserves its a.e. representative equality. On (-ε,ε),
periodicity of f therefore makes F(t+T) and F(t) a.e. equal. Both functions are
continuous there, so positivity of Lebesgue measure on open intervals promotes
that equality to equality at 0. Restrict the recovered AC and derivative facts
to [0,T]. The output asserts F(T)=F(0), not global periodicity of the chosen F.

The actual overlap is essential: ordinary interval weak derivatives alone do
not give matching endpoint traces. This is the one-dimensional periodic-trace
step needed after Sobolev circle slicing in Gu–Yau, Theorem 5.3, pp. 17–18.
It is not itself a Sobolev slicing theorem or either final surface theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open MeasureTheory Set Filter Function
open scoped Topology

namespace CriticalPoint

private theorem eq_endpoints_of_periodic_ae_eq_on_overlap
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
  have hzero := hpoint (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩)
  simpa only [zero_add] using hzero

/-- A periodic L1 representative with an actual weak derivative on an interval
extending beyond both endpoints has an AC representative with matching traces.
The prescribed derivative holds a.e.; no pointwise endpoint derivative is claimed. -/
theorem exists_periodic_ac_representative_of_weak_derivative
    {T ε : ℝ} {f g : ℝ → ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hf : IntegrableOn f (Ioo (-ε) (T + ε)) volume)
    (hg : IntegrableOn g (Ioo (-ε) (T + ε)) volume)
    (hperiod : Function.Periodic f T)
    (hweak : ∀ φ : TestFunction
        (⟨Ioo (-ε) (T + ε), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤,
      (∫ t in Ioo (-ε) (T + ε), f t * deriv (φ : ℝ → ℝ) t) =
        -(∫ t in Ioo (-ε) (T + ε), g t * φ t)) :
    ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F 0 T ∧
      F =ᵐ[volume.restrict (Ioo 0 T)] f ∧
      (∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt F (g t) t) ∧ F T = F 0 := by
  have hwide : -ε < T + ε := by linarith
  obtain ⟨F, hF, hFeq, hFd⟩ :=
    exists_ac_representative_of_weak_derivative_interval hwide hf hg hweak
  have hclosed : uIcc 0 T ⊆ uIcc (-ε) (T + ε) := by
    rw [uIcc_of_le hT.le, uIcc_of_le hwide.le]
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hopen : Ioo 0 T ⊆ Ioo (-ε) (T + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn F (Icc (-ε) (T + ε)) := by
    simpa only [uIcc_of_le hwide.le] using hF.continuousOn
  refine ⟨F, hF.mono hclosed, ae_restrict_of_ae_restrict_of_subset hopen hFeq, ?_, ?_⟩
  · filter_upwards [hFd] with t ht hmem
    exact ht (hclosed hmem)
  · exact eq_endpoints_of_periodic_ae_eq_on_overlap hT hε hperiod
      (hcont.mono Ioo_subset_Icc_self) hFeq

end CriticalPoint
