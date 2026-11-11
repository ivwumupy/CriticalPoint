module

public import CriticalPoint.Geometry.Surface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Tactic.Linarith

/-!
# Smooth local factorization through a regular scalar coordinate

On the production smooth surface, let `s` and `v` be smooth real functions on
an open set. If `dv` vanishes on the kernel of `ds`, then near every point where
`ds` is nonzero, `v` is a smooth function `V` of `s`. The neighborhood maps into
an open real interval on which `V` is smooth. The hypothesis uses the actual
manifold derivatives; no metric or assumption about connected level sets is
needed.

This is the local factorization step in the proof of Proposition 5.5 of
Gu–Yau, `critical-points.pdf`, p. 20. In an ordinary surface chart, complement
the nonzero scalar differential by a linear coordinate. The smooth inverse
function theorem gives coordinates `(s,t)` with a smooth inverse. Restrict
the target to an open rectangle. The kernel hypothesis makes the derivative
of `v` in the transverse direction zero, so the mean value theorem makes it
constant on each vertical interval. A fixed horizontal slice defines the
smooth function `V`. The chain rule transfers both the kernel condition and
nonvanishing of the differential through the original manifold chart.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace CriticalPoint

private lemma scalar_expansion (L : (ℝ × ℝ) →L[ℝ] ℝ) (z : ℝ × ℝ) :
    L z = z.1 * L (1, 0) + z.2 * L (0, 1) := by
  have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
  calc
    L z = L (z.1 • (1, 0) + z.2 • (0, 1)) := congrArg L hz
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

private lemma exists_scalar_complement (L : (ℝ × ℝ) →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ t : (ℝ × ℝ) →L[ℝ] ℝ, (L.prod t).IsInvertible := by
  let a := L (1, 0)
  let b := L (0, 1)
  have hab : 0 < a ^ 2 + b ^ 2 := by
    have h : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hL
      apply ContinuousLinearMap.ext
      intro z
      change L z = 0
      rw [scalar_expansion]
      change z.1 * a + z.2 * b = 0
      simp [hc.1, hc.2]
    rcases h with h | h
    · positivity
    · positivity
  let t : (ℝ × ℝ) →L[ℝ] ℝ :=
    (-b) • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ
  let K := L.prod t
  have hinj : Function.Injective K := by
    apply (injective_iff_map_eq_zero K).2
    intro z hz
    have h₁ : a * z.1 + b * z.2 = 0 := by
      have h := congrArg Prod.fst hz
      change L z = 0 at h
      rw [scalar_expansion L z] at h
      simpa [a, b, mul_comm] using h
    have h₂ : -b * z.1 + a * z.2 = 0 := by
      have h := congrArg Prod.snd hz
      simpa [K, t] using h
    have hz₁ : z.1 = 0 := by
      have h : (a ^ 2 + b ^ 2) * z.1 = 0 := by
        nlinarith [congrArg (fun r : ℝ ↦ a * r) h₁,
          congrArg (fun r : ℝ ↦ b * r) h₂]
      exact (mul_eq_zero.mp h).resolve_left hab.ne'
    have hz₂ : z.2 = 0 := by
      have h : (a ^ 2 + b ^ 2) * z.2 = 0 := by
        nlinarith [congrArg (fun r : ℝ ↦ b * r) h₁,
          congrArg (fun r : ℝ ↦ a * r) h₂]
      exact (mul_eq_zero.mp h).resolve_left hab.ne'
    exact Prod.ext hz₁ hz₂
  let e := (LinearEquiv.ofBijective K.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  exact ⟨t, e, rfl⟩

private lemma exists_scalar_chart {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (s : (ℝ × ℝ) → ℝ) (hs : ContDiffOn ℝ ∞ s D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hne : fderiv ℝ s p ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      p ∈ e.source ∧ e.source ⊆ D ∧ (∀ y, (e y).1 = s y) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨t, hK⟩ := exists_scalar_complement (fderiv ℝ s p) hne
  let F : (ℝ × ℝ) → ℝ × ℝ := fun y ↦ (s y, t y)
  have hF : ContDiffOn ℝ ∞ F D := hs.prodMk t.contDiff.contDiffOn
  have hFp := hF.contDiffAt (hD.mem_nhds hp)
  have hdF : HasFDerivAt F ((fderiv ℝ s p).prod t) p :=
    ((hs.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.prodMk
      t.hasFDerivAt
  have hK' : (fderiv ℝ F p).IsInvertible := hdF.fderiv ▸ hK
  have hevent : ∀ᶠ y in 𝓝 p, (fderiv ℝ F y).IsInvertible :=
    (hFp.continuousAt_fderiv (by simp)).eventually hK'.eventually_nhds
  obtain ⟨O, hOprop, hO, hpO⟩ := eventually_nhds_iff.mp (hevent.and (hD.mem_nhds hp))
  obtain ⟨K, hK⟩ := hK
  have hdK : HasFDerivAt F (K : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := hK.symm ▸ hdF
  let e₀ := hFp.toOpenPartialHomeomorph F hdK (by simp)
  let e := e₀.restr O
  have hes : ∀ y ∈ e.source, (fderiv ℝ F y).IsInvertible ∧ y ∈ D := by
    intro y hy
    exact hOprop y (interior_subset hy.2)
  refine ⟨e, ⟨hFp.mem_toOpenPartialHomeomorph_source hdK (by simp), ?_⟩,
    fun y hy ↦ (hes y hy).2, fun _ ↦ rfl, hF.mono (fun y hy ↦ (hes y hy).2), ?_⟩
  · simpa [hO.interior_eq] using hpO
  · intro q hq
    obtain ⟨hqinv, hqD⟩ := hes (e.symm q) (e.map_target hq)
    obtain ⟨Kq, hKq⟩ := hqinv
    have hFq := hF.contDiffAt (hD.mem_nhds hqD)
    have hdKq : HasFDerivAt e (Kq : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (e.symm q) :=
      hKq.symm ▸ (hFq.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hq hdKq hFq).contDiffWithinAt

private lemma scalar_factorization_in_coordinates
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (s v : (ℝ × ℝ) → ℝ)
    (hs : ContDiffOn ℝ ∞ s D) (hv : ContDiffOn ℝ ∞ v D)
    (hker : ∀ y ∈ D, ∀ z, fderiv ℝ s y z = 0 → fderiv ℝ v y z = 0)
    {p : ℝ × ℝ} (hp : p ∈ D) (hne : fderiv ℝ s p ≠ 0) :
    ∃ (W : Set (ℝ × ℝ)) (V : ℝ → ℝ) (a b : ℝ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ D ∧ a < b ∧ MapsTo s W (Ioo a b) ∧
      ContDiffOn ℝ ∞ V (Ioo a b) ∧ ∀ y ∈ W, v y = V (s y) := by
  obtain ⟨e, hpe, heD, hes, _he, heinv⟩ := exists_scalar_chart hD s hs hp hne
  have hep := e.map_source hpe
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp
    (show e.target ∈ 𝓝 (e p).1 ×ˢ 𝓝 (e p).2 by
      rw [← nhds_prod_eq]; exact e.open_target.mem_nhds hep)
  obtain ⟨a, b, hpab, habA⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨c, d, hpcd, hcdB⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  have hrect : Ioo a b ×ˢ Ioo c d ⊆ e.target :=
    (Set.prod_mono habA hcdB).trans hAB
  let W := e.source ∩ e ⁻¹' (Ioo a b ×ˢ Ioo c d)
  let G : (ℝ × ℝ) → ℝ := v ∘ e.symm
  let V : ℝ → ℝ := fun u ↦ G (u, (e p).2)
  have hG : ContDiffOn ℝ ∞ G e.target :=
    hv.comp heinv (fun q hq ↦ heD (e.map_target hq))
  have hscoord : ∀ q ∈ e.target, s (e.symm q) = q.1 := by
    intro q hq
    rw [← hes, e.right_inv hq]
  have htrans : ∀ q ∈ e.target, fderiv ℝ G q (0, 1) = 0 := by
    intro q hq
    have hqD := heD (e.map_target hq)
    have hsi := (hs.contDiffAt (hD.mem_nhds hqD)).differentiableAt (by simp)
    have hvi := (hv.contDiffAt (hD.mem_nhds hqD)).differentiableAt (by simp)
    have hei := (heinv.contDiffAt (e.open_target.mem_nhds hq)).differentiableAt (by simp)
    have heq : s ∘ e.symm =ᶠ[𝓝 q] Prod.fst :=
      eventually_of_mem (e.open_target.mem_nhds hq) fun z hz ↦ hscoord z hz
    have hzero : fderiv ℝ s (e.symm q) (fderiv ℝ e.symm q (0, 1)) = 0 := by
      have heq' := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1)) heq.fderiv_eq
      rw [fderiv_comp q hsi hei] at heq'
      rw [hasFDerivAt_fst.fderiv] at heq'
      convert! heq' using 1
    change fderiv ℝ (v ∘ e.symm) q (0, 1) = 0
    rw [fderiv_comp q hvi hei, ContinuousLinearMap.comp_apply]
    exact hker (e.symm q) hqD _ hzero
  have hV : ContDiffOn ℝ ∞ V (Ioo a b) :=
    hG.comp (contDiffOn_id.prodMk contDiffOn_const) (fun u hu ↦ hrect ⟨hu, hpcd⟩)
  refine ⟨W, V, a, b, e.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo),
    ⟨hpe, hpab, hpcd⟩, fun y hy ↦ heD hy.1, hpab.1.trans hpab.2,
    ?_, hV, ?_⟩
  · intro y hy
    rw [← hes y]
    exact hy.2.1
  · intro y hy
    have hslice : ∀ t ∈ Ioo c d, HasDerivAt (fun t ↦ G ((e y).1, t)) 0 t := by
      intro t ht
      have hqt : ((e y).1, t) ∈ e.target := hrect ⟨hy.2.1, ht⟩
      have hdG := ((hG.contDiffAt (e.open_target.mem_nhds hqt)).differentiableAt
        (by simp)).hasFDerivAt
      have hd := hdG.comp_hasDerivAt t
        ((hasDerivAt_const t (e y).1).prodMk (hasDerivAt_id t))
      rw [htrans _ hqt] at hd
      convert! hd using 1
    have hcst : G ((e y).1, (e y).2) = G ((e y).1, (e p).2) :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht ↦ (hslice t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hslice t ht).deriv) hy.2.2 hpcd
    change G (e y) = G ((e y).1, (e p).2) at hcst
    change v (e.symm (e y)) = V ((e y).1) at hcst
    simpa only [e.left_inv hy.1, hes y] using hcst

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold model ∞ M]

/-- Near a regular point of a smooth real function, every smooth real function
whose differential vanishes on its kernel is a smooth function of that coordinate. -/
theorem exists_local_scalar_factorization_of_ker_le
    {D : Set M} (hD : IsOpen D) (s v : M → ℝ)
    (hs : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ s D)
    (hv : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ v D)
    (hker : ∀ y ∈ D, ∀ z, mfderiv model 𝓘(ℝ, ℝ) s y z = 0 →
      mfderiv model 𝓘(ℝ, ℝ) v y z = 0)
    {x : M} (hx : x ∈ D) (hne : mfderiv model 𝓘(ℝ, ℝ) s x ≠ 0) :
    ∃ (W : Set M) (V : ℝ → ℝ) (a b : ℝ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧ a < b ∧ MapsTo s W (Ioo a b) ∧
      ContDiffOn ℝ ∞ V (Ioo a b) ∧ ∀ y ∈ W, v y = V (s y) := by
  let k : Plane ≃L[ℝ] (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  let c₀ := (chartAt Plane x).restr D
  let c := c₀.trans k.toHomeomorph.toOpenPartialHomeomorph
  have hcx : x ∈ c.source := by
    refine ⟨⟨mem_chart_source Plane x, ?_⟩, Set.mem_univ _⟩
    simpa only [hD.interior_eq] using hx
  have hcD : c.source ⊆ D := fun y hy ↦ interior_subset hy.1.2
  have hcinv : ∀ q ∈ c.target, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) model ∞ c.symm q := by
    intro q hq
    have hqt : k.symm q ∈ (chartAt Plane x).target := hq.2.1
    have hchart : ContMDiffAt model model ∞ (chartAt Plane x).symm (k.symm q) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt Plane x).open_target.mem_nhds hqt)
    exact hchart.comp q k.symm.contDiff.contMDiff.contMDiffAt
  have hcs : ContMDiffAt model 𝓘(ℝ, ℝ × ℝ) ∞ c x := by
    have hchart : ContMDiffAt model model ∞ (chartAt Plane x) x :=
      contMDiffOn_chart.contMDiffAt ((chartAt Plane x).open_source.mem_nhds
        (mem_chart_source Plane x))
    exact k.contDiff.contMDiff.contMDiffAt.comp x hchart
  let S : (ℝ × ℝ) → ℝ := s ∘ c.symm
  let U : (ℝ × ℝ) → ℝ := v ∘ c.symm
  have hS : ContDiffOn ℝ ∞ S c.target := by
    intro q hq
    exact (((hs.contMDiffAt (hD.mem_nhds (hcD (c.map_target hq)))).comp q
      (hcinv q hq)).contDiffAt).contDiffWithinAt
  have hU : ContDiffOn ℝ ∞ U c.target := by
    intro q hq
    exact (((hv.contMDiffAt (hD.mem_nhds (hcD (c.map_target hq)))).comp q
      (hcinv q hq)).contDiffAt).contDiffWithinAt
  have hcoordderiv (f : M → ℝ) (hf : ContMDiffOn model 𝓘(ℝ, ℝ) ∞ f D)
      (q : ℝ × ℝ) (hq : q ∈ c.target) :
      fderiv ℝ (f ∘ c.symm) q = (mfderiv model 𝓘(ℝ, ℝ) f (c.symm q)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) model c.symm q) := by
    have heq := mfderiv_comp q
      ((hf.contMDiffAt (hD.mem_nhds (hcD (c.map_target hq)))).mdifferentiableAt (by simp))
      ((hcinv q hq).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at heq
    exact heq
  have hker' : ∀ q ∈ c.target, ∀ z, fderiv ℝ S q z = 0 → fderiv ℝ U q z = 0 := by
    intro q hq z hz
    change fderiv ℝ (s ∘ c.symm) q z = 0 at hz
    change fderiv ℝ (v ∘ c.symm) q z = 0
    rw [hcoordderiv s hs q hq] at hz
    change mfderiv model 𝓘(ℝ, ℝ) s (c.symm q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) model c.symm q z) = 0 at hz
    rw [hcoordderiv v hv q hq]
    exact hker _ (hcD (c.map_target hq)) _ hz
  have hne' : fderiv ℝ S (c x) ≠ 0 := by
    intro hz
    apply hne
    have heq : S ∘ c =ᶠ[𝓝 x] s :=
      (c.eventually_left_inverse hcx).mono fun y hy ↦ congrArg s hy
    have hchain := mfderiv_comp x
      ((hS.contDiffAt (c.open_target.mem_nhds (c.map_source hcx))).differentiableAt
        (by simp) |>.mdifferentiableAt)
      (hcs.mdifferentiableAt (by simp))
    rw [heq.mfderiv_eq, mfderiv_eq_fderiv, hz] at hchain
    simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at hchain
    convert! hchain using 1
  obtain ⟨O, V, a, b, hO, hxO, hOc, hab, hSO, hV, hfactor⟩ :=
    scalar_factorization_in_coordinates c.open_target S U hS hU hker' (c.map_source hcx) hne'
  refine ⟨c.source ∩ c ⁻¹' O, V, a, b, c.isOpen_inter_preimage hO,
    ⟨hcx, hxO⟩, fun y hy ↦ hcD hy.1, hab, ?_, hV, ?_⟩
  · intro y hy
    have h := hSO hy.2
    simpa only [S, Function.comp_apply, c.left_inv hy.1] using h
  · intro y hy
    have h := hfactor (c y) hy.2
    simpa only [U, S, Function.comp_apply, c.left_inv hy.1] using h

end CriticalPoint
