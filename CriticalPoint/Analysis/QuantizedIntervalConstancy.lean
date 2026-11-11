module

public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Linarith

/-!
# Constancy of continuous quantized scalar functions

A continuous real function taking values in the integer multiples of a
nonzero period is constant on every preconnected set. In particular, a
quantized angular integral continuous in a punctured radial interval has a
right limit at zero. No differentiability or uniform integral bound is needed.
-/

public section

open Filter Set Topology
open scoped Topology

namespace CriticalPoint

/-- Continuity and quantization force equality at any two points of a
preconnected set. -/
theorem eq_of_continuousOn_quantized
    {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    (f : X → ℝ) (T : ℝ) (hT : T ≠ 0) (hf : ContinuousOn f S)
    (hq : ∀ x ∈ S, ∃ k : ℤ, f x = (k : ℝ) * T)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have hm : MapsTo (fun z ↦ f z / T) S (range ((↑) : ℤ → ℝ)) := by
    intro z hz
    obtain ⟨k, hk⟩ := hq z hz
    exact ⟨k, by simp [hk, hT]⟩
  have heq := hS.constant_of_mapsTo
    Real.isClosedEmbedding_intCast.isEmbedding.isInducing.isDiscrete_range
    (hf.div_const T) hm hx hy
  exact (div_left_inj' hT).mp heq

/-- A continuous quantized function on a nonempty preconnected set is one
fixed integer multiple of its period. -/
theorem exists_const_of_continuousOn_quantized
    {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    (hne : S.Nonempty) (f : X → ℝ) (T : ℝ) (hT : T ≠ 0)
    (hf : ContinuousOn f S)
    (hq : ∀ x ∈ S, ∃ k : ℤ, f x = (k : ℝ) * T) :
    ∃ k : ℤ, ∀ x ∈ S, f x = (k : ℝ) * T := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨k, hk⟩ := hq y hy
  exact ⟨k, fun x hx ↦ (eq_of_continuousOn_quantized hS f T hT hf hq hx hy).trans hk⟩

/-- A continuous quantized function is constant on a nonempty open interval. -/
theorem exists_const_on_Ioo_of_continuousOn_quantized
    (f : ℝ → ℝ) (a b T : ℝ) (hab : a < b) (hT : T ≠ 0)
    (hf : ContinuousOn f (Ioo a b))
    (hq : ∀ x ∈ Ioo a b, ∃ k : ℤ, f x = (k : ℝ) * T) :
    ∃ k : ℤ, ∀ x ∈ Ioo a b, f x = (k : ℝ) * T :=
  exists_const_of_continuousOn_quantized isPreconnected_Ioo
    (nonempty_Ioo.mpr hab) f T hT hf hq

/-- Quantization and continuity on a punctured right interval produce an
actual quantized right limit. -/
theorem exists_tendsto_of_continuousOn_quantized
    (f : ℝ → ℝ) (δ T : ℝ) (hδ : 0 < δ) (hT : T ≠ 0)
    (hf : ContinuousOn f (Ioo 0 δ))
    (hq : ∀ r ∈ Ioo 0 δ, ∃ k : ℤ, f r = (k : ℝ) * T) :
    ∃ k : ℤ, (∀ r ∈ Ioo 0 δ, f r = (k : ℝ) * T) ∧
      Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 ((k : ℝ) * T)) := by
  obtain ⟨k, hk⟩ := exists_const_on_Ioo_of_continuousOn_quantized f 0 δ T hδ hT hf hq
  refine ⟨k, hk, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  exact (hk r hr).symm

end CriticalPoint
