module

public import CriticalPoint.Analysis.SmoothProjectionDisk

/-! Local representatives of the logarithm and projection coefficients on a punctured disk. -/

public section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff

namespace CriticalPoint

/-- Changing all three coefficients on a null set preserves regularity at every center. -/
theorem IsRegularProjectionCenter.congr_ae {U : Set ℂ} {w a b W A B : ℂ → ℝ} {z : ℂ}
    (h : IsRegularProjectionCenter U w a b z)
    (hw : w =ᵐ[volume.restrict U] W) (ha : a =ᵐ[volume.restrict U] A)
    (hb : b =ᵐ[volume.restrict U] B) : IsRegularProjectionCenter U W A B z := by
  obtain ⟨r, hr, hU, f, g, k, hf, hfs, hgs, hks, hfe, hge, hke⟩ := h
  have hsub := ball_subset_closedBall.trans hU
  exact ⟨r, hr, hU, f, g, k, hf, hfs, hgs, hks,
    hfe.trans (ae_restrict_of_ae_restrict_of_subset hsub hw),
    hge.trans (ae_restrict_of_ae_restrict_of_subset hsub ha),
    hke.trans (ae_restrict_of_ae_restrict_of_subset hsub hb)⟩

/-- Regularity at a center depends only on the germ of the open domain at that point. -/
theorem isRegularProjectionCenter_iff_of_subset {U V : Set ℂ} {w a b : ℂ → ℝ} {z : ℂ}
    (hVU : V ⊆ U) (hV : V ∈ 𝓝 z) :
    IsRegularProjectionCenter V w a b z ↔ IsRegularProjectionCenter U w a b z := by
  constructor
  · rintro ⟨r, hr, hsub, h⟩
    exact ⟨r, hr, hsub.trans hVU, h⟩
  · rintro ⟨r, hr, _, f, g, k, hf, hfs, hgs, hks, hfe, hge, hke⟩
    obtain ⟨s, hs, hsV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
    have hsub : ball z (min r s) ⊆ ball z r := ball_subset_ball (min_le_left ..)
    exact ⟨min r s, lt_min hr hs, (closedBall_subset_closedBall (min_le_right ..)).trans hsV,
      f, g, k, fun x hx ↦ hf x (hsub hx), hfs.mono hsub, hgs.mono hsub, hks.mono hsub,
      ae_restrict_of_ae_restrict_of_subset hsub hfe, ae_restrict_of_ae_restrict_of_subset hsub hge,
      ae_restrict_of_ae_restrict_of_subset hsub hke⟩

private theorem glue_scalar_representatives {S : Set ℂ} (hS : IsOpen S)
    (U : S → Set ℂ) (hU : ∀ p, IsOpen (U p)) (hpU : ∀ p : S, (p : ℂ) ∈ U p)
    (f : S → ℂ → ℝ) (u : ℂ → ℝ)
    (hf : ∀ p, ContDiffOn ℝ ∞ (f p) (U p)) (he : ∀ p, f p =ᵐ[volume.restrict (U p)] u) :
    ∃ F : ℂ → ℝ, ContDiffOn ℝ ∞ F S ∧ F =ᵐ[volume.restrict S] u ∧
      ∀ p : S, F =ᶠ[𝓝 (p : ℂ)] f p := by
  classical
  let O (p : S) := U p ∩ S
  have ho (p : S) : IsOpen (O p) := (hU p).inter hS
  have hmem (p : S) : (p : ℂ) ∈ O p := ⟨hpU p, p.property⟩
  let F (x : ℂ) := if h : x ∈ S then f ⟨x, h⟩ x else u x
  have hov (p q : S) : EqOn (f p) (f q) (U p ∩ U q) := by
    apply (volume : Measure ℂ).eqOn_open_of_ae_eq _
      ((hU p).inter (hU q)) ((hf p).continuousOn.mono inter_subset_left)
      ((hf q).continuousOn.mono inter_subset_right)
    have hp : f p =ᵐ[volume.restrict (U p ∩ U q)] u :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (he p)
    have hq : f q =ᵐ[volume.restrict (U p ∩ U q)] u :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (he q)
    exact hp.trans hq.symm
  have heq (p : S) : EqOn F (f p) (O p) := by
    intro x hx
    simp only [F, dite_eq_left hx.2]
    exact hov ⟨x, hx.2⟩ p ⟨hpU ⟨x, hx.2⟩, hx.1⟩
  have hnh (p : S) := (heq p).eventuallyEq_of_mem ((ho p).mem_nhds (hmem p))
  refine ⟨F, ?_, ?_, hnh⟩
  · intro x hx
    let p : S := ⟨x, hx⟩
    exact (((hf p).contDiffAt ((hU p).mem_nhds (hpU p))).congr_of_eventuallyEq
      (hnh p)).contDiffWithinAt
  · obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable O ho
    have hc : S ⊆ ⋃ p, O p := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
    rw [← ht.trans (Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_right) hc)]
    apply (ae_restrict_biUnion_iff O htc _).mpr
    intro p _
    filter_upwards [ae_restrict_mem (ho p).measurableSet,
      ae_restrict_of_ae_restrict_of_subset (show O p ⊆ U p from inter_subset_left) (he p)]
      with x hx hxe using (heq p hx).trans hxe

/-- Smooth representatives on the punctured disk agree almost everywhere on the full
disk because its center has zero area. The logarithm is harmonic away from the center. -/
theorem exists_punctured_projection_representatives {U : Set ℂ} {c : ℂ} {r : ℝ}
    {w a b : ℂ → ℝ}
    (hreg : ∀ z ∈ ball c r \ {c}, IsRegularProjectionCenter U w a b z) :
    ∃ W A B : ℂ → ℝ, HarmonicOnNhd W (ball c r \ {c}) ∧
      ContDiffOn ℝ ∞ W (ball c r \ {c}) ∧ ContDiffOn ℝ ∞ A (ball c r \ {c}) ∧
      ContDiffOn ℝ ∞ B (ball c r \ {c}) ∧ W =ᵐ[volume.restrict (ball c r)] w ∧
      A =ᵐ[volume.restrict (ball c r)] a ∧ B =ᵐ[volume.restrict (ball c r)] b := by
  classical
  let S := ball c r \ {c}
  have hS : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  have h (p : S) := hreg p p.property
  choose R hR _ f g k hhar hf hg hk hfe hge hke using h
  let V (p : S) := ball (p : ℂ) (R p)
  have hpV (p : S) : (p : ℂ) ∈ V p := mem_ball_self (hR p)
  obtain ⟨W, hW, hWe, hnear⟩ := glue_scalar_representatives hS V (fun _ ↦ isOpen_ball) hpV f w hf hfe
  obtain ⟨A, hA, hAe, _⟩ := glue_scalar_representatives hS V (fun _ ↦ isOpen_ball) hpV g a hg hge
  obtain ⟨B, hB, hBe, _⟩ := glue_scalar_representatives hS V (fun _ ↦ isOpen_ball) hpV k b hk hke
  have he : volume.restrict S = volume.restrict (ball c r) :=
    Measure.restrict_congr_set (by
      filter_upwards [show ∀ᵐ z : ℂ ∂volume, z ∉ ({c} : Set ℂ) from
        (Set.countable_singleton c).ae_notMem volume] with z hz
      simp [S, hz])
  rw [he] at hWe hAe hBe
  exact ⟨W, A, B, fun z hz ↦ (harmonicAt_congr_nhds (hnear ⟨z, hz⟩)).mpr
    (hhar ⟨z, hz⟩ z (hpV ⟨z, hz⟩)), hW, hA, hB, hWe, hAe, hBe⟩

end CriticalPoint
