module

public import CriticalPoint.Analysis.UniformOscillatoryPeaks
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Tactic

/-! Continuous polar phase of the angular amplitude in Gu–Yau, Proposition 7.11. -/

public section
open Complex Filter Function Set
open scoped ComplexConjugate Topology
namespace CriticalPoint

private theorem exists_log_real_open {S : Set ℝ} (hS : IsOpen S)
    {g : ℝ → ℂ} (hg : ContinuousOn g S) (hn : ∀ x ∈ S, g x ≠ 0) :
    ∃ f : ℝ → ℂ, ContinuousOn f S ∧ EqOn (exp ∘ f) g S := by
  classical
  let logOn (s : Set ℝ) := ∃ f : ℝ → ℂ, ContinuousOn f s ∧ EqOn (exp ∘ f) g s
  let L (s : Set ℝ) := if h : logOn s then h.choose else fun _ ↦ 0
  have hL {x : ℝ} (hx : x ∈ S) : ContinuousOn (L (connectedComponentIn S x)) (connectedComponentIn S x) ∧
      EqOn (exp ∘ L (connectedComponentIn S x)) g (connectedComponentIn S x) := by
    let K := connectedComponentIn S x
    have hc := (isPreconnected_connectedComponentIn (F := S) (x := x)).convex
    have : ContractibleSpace K := hc.contractibleSpace ⟨x, mem_connectedComponentIn hx⟩
    have H : logOn K := Complex.exists_continuousOn_eqOn_exp_comp
      (show IsSimplyConnected K from inferInstanceAs (SimplyConnectedSpace K))
      hS.connectedComponentIn (hg.mono (connectedComponentIn_subset S x))
      (by rintro ⟨y,hy,he⟩; exact hn y (connectedComponentIn_subset S x hy) he)
    change ContinuousOn (L K) K ∧ EqOn (exp ∘ L K) g K
    rw [show L K = H.choose from dite_eq_left H]
    exact H.choose_spec
  refine ⟨fun x ↦ L (connectedComponentIn S x) x, ?_, fun x hx ↦ (hL hx).2 (mem_connectedComponentIn hx)⟩
  intro x hx
  have ho : IsOpen (connectedComponentIn S x) := hS.connectedComponentIn
  have hmem := ho.mem_nhds (mem_connectedComponentIn hx)
  apply ContinuousAt.continuousWithinAt
  apply ((hL hx).1.continuousAt hmem).congr_of_eventuallyEq
  filter_upwards [hmem] with y hy
  rw [connectedComponentIn_eq hy]

private theorem circle_exists_log (A : Circle → ℂ) (hA : Continuous A)
    (hs : ∀ z, A (-z) = conj (A z)) :
    ∃ L : Circle → ℂ, ContinuousOn L {z | A z ≠ 0} ∧
      ∀ z, A z ≠ 0 → exp (L z) = A z := by
  classical
  by_cases hzero : ∃ z, A z = 0
  · obtain ⟨w, hw⟩ := hzero
    let p (t : ℝ) := (-w) * Circle.exp t
    let d (z : Circle) := z / (-w)
    let a (z : Circle) := arg (d z)
    have hpd (z : Circle) : p (a z) = z := by
      change -w * Circle.exp (arg (d z)) = z
      rw [Circle.exp_arg]
      simp [d]
    let S := {t : ℝ | A (p t) ≠ 0}
    have hp : Continuous p := continuous_const.mul Circle.exp.continuous
    have hS : IsOpen S := isOpen_ne_fun (hA.comp hp) continuous_const
    obtain ⟨f, hf, he⟩ := exists_log_real_open hS (hA.comp hp).continuousOn (fun _ h ↦ h)
    refine ⟨f ∘ a, hf.comp ?_ (fun z hz ↦ by simpa [S, hpd] using hz), fun z hz ↦ ?_⟩
    · intro z hz
      have hd : d z ≠ -1 := by
        intro h
        have hz' : z = w := by
          calc z = d z * (-w) := (div_mul_cancel ..).symm
               _ = w := by rw [h]; simp
        exact hz (hz' ▸ hw)
      have ha : (d z : ℂ) ∈ slitPlane := mem_slitPlane_iff_arg.mpr
        ⟨fun h ↦ hd (Circle.injective_arg (by simpa [arg_neg_one] using h)), (d z).coe_ne_zero⟩
      have hdc : Continuous d := by dsimp [d]; fun_prop
      exact (((continuousAt_arg ha).comp continuous_subtype_val.continuousAt).comp
        hdc.continuousAt).continuousWithinAt
    · exact (he (show a z ∈ S by simpa [S, hpd] using hz)).trans (congrArg A (hpd z))
  · push Not at hzero
    let g (t : ℝ) := A (Circle.exp t)
    obtain ⟨f,hf,hfe⟩ := exists_log_real_open isOpen_univ
      (hA.comp Circle.exp.continuous).continuousOn (fun x _ ↦ hzero _)
    have hf' : Continuous f := continuousOn_univ.mp hf
    have he (t : ℝ) : exp (f t) = g t := hfe (mem_univ _)
    let d (t : ℝ) := f (t + Real.pi) - conj (f t)
    have hd : Continuous d := (hf'.comp (continuous_id.add continuous_const)).sub
      (continuous_conj.comp hf')
    have hd₁ (t : ℝ) : exp (d t) = 1 := by
      dsimp only [d]
      rw [exp_sub, exp_conj, he, he]
      dsimp only [g]
      rw [Circle.exp_add, show Circle.exp Real.pi = -1 from Subtype.ext (by simp [Circle.coe_exp]),
        mul_neg_one, hs, div_self (by simpa using hzero (Circle.exp t))]
    have hc (t u : ℝ) : d t = d u :=
      Complex.isCoveringMap_exp.const_of_comp hd
        (fun x y ↦ Subtype.ext ((hd₁ x).trans (hd₁ y).symm)) t u
    have hper : Periodic (fun t ↦ (f t).im) (2 * Real.pi) := by
      intro t
      have h := congrArg Complex.im (hc (t + Real.pi) t)
      simp only [d, sub_im, conj_im] at h
      rw [show t + 2 * Real.pi = t + Real.pi + Real.pi by ring]
      linarith
    let phase (z : Circle) := (f (arg z)).im
    have hphase (t : ℝ) : phase (Circle.exp t) = (f t).im := by
      obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp t))
      change (f (arg (Circle.exp t))).im = _
      rw [hn]
      exact hper.int_mul n t
    have hcont : Continuous phase :=
      (Circle.isCoveringMap_exp.isQuotientMap Circle.leftInverse_exp_arg.surjective).continuous_iff.mpr
        (by change Continuous (fun x ↦ phase (Circle.exp x)); rw [funext hphase]; exact continuous_im.comp hf')
    refine ⟨fun z ↦ f (arg z), ?_, fun z _ ↦ by simpa [g] using he (arg z)⟩
    have hre (z : Circle) : (f (arg z)).re = Real.log ‖A z‖ := by
      have h := congrArg (fun a : ℂ ↦ Real.log ‖a‖) (he (arg z))
      simpa [g, norm_exp] using h
    have hcRe : Continuous (fun z : Circle ↦ (f (arg z)).re) :=
      (funext hre) ▸ (hA.norm.log (fun z ↦ norm_ne_zero_iff.mpr (hzero z)))
    have hc : Continuous (fun z : Circle ↦ ((f (arg z)).re : ℂ) + (phase z : ℂ) * I) :=
      (continuous_ofReal.comp hcRe).add ((continuous_ofReal.comp hcont).mul continuous_const)
    simpa only [phase, re_add_im] using hc.continuousOn

/-- An angular field with antipodal conjugation has a continuous argument on
its nonvanishing locus. Its polar decomposition holds at every direction. -/
theorem exists_phase_of_antipodal_conj (A : Metric.sphere (0 : Plane) 1 → ℂ)
    (hA : Continuous A) (hs : ∀ z, A (-z) = conj (A z)) :
    ∃ ψ : Metric.sphere (0 : Plane) 1 → ℝ, ContinuousOn ψ {z | A z ≠ 0} ∧
      ∀ z, (‖A z‖ : ℂ) * exp (ψ z * I) = A z := by
  let e := Complex.orthonormalBasisOneI.repr
  let toDir (z : Circle) : Metric.sphere (0 : Plane) 1 :=
    ⟨e z, mem_sphere_zero_iff_norm.mpr ((e.norm_map _).trans z.norm_coe)⟩
  let fromDir (z : Metric.sphere (0 : Plane) 1) : Circle :=
    ⟨e.symm z, mem_sphere_zero_iff_norm.mpr
      ((e.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp z.property))⟩
  have hdir (z) : toDir (fromDir z) = z := Subtype.ext (e.apply_symm_apply _)
  have htc : Continuous toDir := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hfc : Continuous fromDir := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hneg (z : Circle) : toDir (-z) = -toDir z := Subtype.ext (e.map_neg _)
  obtain ⟨L,hL,he⟩ := circle_exists_log (A ∘ toDir) (hA.comp htc)
    (fun z ↦ by simpa only [comp_apply, hneg] using hs (toDir z))
  refine ⟨fun z ↦ (L (fromDir z)).im, continuous_im.comp_continuousOn (hL.comp hfc.continuousOn
    (fun z hz ↦ by simpa only [mem_ofPred_eq, comp_apply, hdir] using hz)), ?_⟩
  intro z
  by_cases hz : A z = 0
  · simp [hz]
  · have hl : exp (L (fromDir z)) = A z := by
      simpa only [comp_apply, hdir] using he (fromDir z) (by simpa only [comp_apply, hdir] using hz)
    rw [← hl, norm_exp, ofReal_exp, ← exp_add, re_add_im]

/-- The complex leading term of Proposition 7.11 yields the real cosine
asymptotic used to count disjoint peaks in Corollary 6.11. -/
theorem exists_cosine_asymptotic_of_antipodal_conj (U : Plane → ℝ)
    (A : Metric.sphere (0 : Plane) 1 → ℂ) (hA : Continuous A)
    (hs : ∀ z, A (-z) = conj (A z)) (b : ℝ) (hb : b ≠ 0) (α : ℝ)
    (hne : ∃ z, A z ≠ 0)
    (hasym : ∀ ε > 0, ∀ᶠ r : ℝ in atTop, ∀ z : Metric.sphere (0 : Plane) 1,
      |√r * U (r • (z : Plane)) - b * (exp ((r + α) * I) * A z).re| < ε) :
    ∃ p ψ : Metric.sphere (0 : Plane) 1 → ℝ, Continuous p ∧ (∃ z, p z ≠ 0) ∧
      ContinuousOn ψ {z | p z ≠ 0} ∧ ∀ ε > 0, ∀ᶠ r : ℝ in atTop,
        ∀ z : Metric.sphere (0 : Plane) 1,
          |√r * U (r • (z : Plane)) - p z * Real.cos (r + ψ z)| < ε := by
  obtain ⟨θ,hθ,hpolar⟩ := exists_phase_of_antipodal_conj A hA hs
  obtain ⟨z,hz⟩ := hne
  refine ⟨fun z ↦ b * ‖A z‖, fun z ↦ α + θ z, continuous_const.mul hA.norm,
    ⟨z, mul_ne_zero hb (norm_ne_zero_iff.mpr hz)⟩,
    continuousOn_const.add (hθ.mono (fun z hz hzero ↦ hz (by simp [hzero]))), ?_⟩
  intro ε hε
  filter_upwards [hasym ε hε] with r hr
  intro z
  have hp : exp ((r + α) * I) * A z = (‖A z‖ : ℂ) * exp ((r + (α + θ z)) * I) := by
    nth_rw 1 [← hpolar z]
    rw [← mul_assoc, mul_comm _ (‖A z‖ : ℂ), mul_assoc, ← exp_add]
    ring_nf
  have he : (exp (((r : ℂ) + ((α : ℂ) + (θ z : ℂ))) * I)).re =
      Real.cos (r + (α + θ z)) := by
    rw [← ofReal_add, ← ofReal_add, exp_ofReal_mul_I_re]
  simpa only [hp, re_ofReal_mul, he, mul_assoc] using hr z

end CriticalPoint
