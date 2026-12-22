module

public import ScalarSTLC.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A finite concatenation produces a genuine absolutely continuous solution.
The times of the joins, including joins with a zero-length piece, form a null set. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

open scoped NNReal

namespace Bang

variable {u : ℝ → ℝ} {d : ℝ}

lemma duration (h : Bang d u) : 0 ≤ d := by
  induction h with
  | plus hd | minus hd => exact hd
  | join _ _ h g => exact add_nonneg h g

lemma measurable (h : Bang d u) : Measurable u := by
  induction h with
  | plus | minus => exact measurable_const
  | join _ _ hu hv =>
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) hu
      (hv.comp (measurable_id.sub measurable_const))

lemma values (h : Bang d u) (s : ℝ) : u s = 1 ∨ u s = -1 := by
  induction h generalizing s with
  | plus | minus => simp
  | join _ _ hu hv =>
    dsimp
    split
    · exact hu _
    · exact hv _

lemma admissible (h : Bang d u) : Admissible d u := by
  refine ⟨h.measurable.nullMeasurable, Eventually.of_forall (fun s => ?_)⟩
  rcases h.values s with hs|hs <;> simp [hs]

end Bang

/-- Strengthened solution predicate used during concatenation only. -/
def Realizes (d : ℝ) (p w : E) : Prop :=
  ∃ (γ : ℝ → E) (u : ℝ → ℝ), Bang d u ∧ γ 0 = p ∧ γ d = w ∧
    (∃ K, LipschitzOnWith K γ (Icc 0 d)) ∧
    ∀ᵐ t ∂volume, t ∈ Icc 0 d → HasDerivAt γ (rhs X (γ t) (u t)) t

namespace Realizes

variable {p w r : E} {d e : ℝ}

lemma toBang (h : Realizes d 0 w) : w ∈ bangEndpoints X d := by
  obtain ⟨γ,u,hu,h0,hd,⟨K,hK⟩,he⟩ := h
  rw [← uIcc_of_le hu.duration] at hK
  exact ⟨γ,u,h0,hd,hu,hK.absolutelyContinuousOnInterval,
    hu.admissible, (ae_restrict_iff' measurableSet_Icc).mpr he⟩

lemma piece {γ : ℝ → E} {u : ℝ} (hu : Bang d (fun _ => u))
    (hc : ContDiff ℝ 1 γ) (hd : ∀ s, HasDerivAt γ (rhs X (γ s) u) s) :
    Realizes d (γ 0) (γ d) := by
  refine ⟨γ,_,hu,rfl,rfl,?_,Eventually.of_forall (fun t _ => hd t)⟩
  exact hc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc

lemma trans (h : Realizes d p w) (g : Realizes e w r) : Realizes (d+e) p r := by
  obtain ⟨f,u,hu,hf₀,hf,⟨K,hK⟩,he⟩ := h
  obtain ⟨g,v,hv,hg₀,hg,⟨L,hL⟩,he'⟩ := g
  let γ : ℝ → E := fun t => f (min t d) + g (max (t-d) 0) - w
  have hd := hu.duration
  have he₀ := hv.duration
  have left (t : ℝ) (ht : t ≤ d) : γ t = f t := by
    simp [γ, min_eq_left ht, max_eq_right (sub_nonpos.mpr ht), hg₀]
  have right (t : ℝ) (ht : d ≤ t) : γ t = g (t-d) := by
    simp [γ, min_eq_right ht, max_eq_left (sub_nonneg.mpr ht), hf]
  refine ⟨γ,_,hu.join hv,(left 0 hd).trans hf₀,?_,?_,?_⟩
  · rw [right _ (by linarith), add_sub_cancel_left, hg]
  · have hf' := hK.comp (LipschitzWith.id.min_const d).lipschitzOnWith
      (s := Icc (0:ℝ) (d+e)) (by
        intro t ht
        exact ⟨le_min ht.1 hd, min_le_right _ _⟩)
    have hg' := hL.comp
      ((LipschitzWith.id.sub (LipschitzWith.const d)).max_const 0).lipschitzOnWith
      (s := Icc (0:ℝ) (d+e)) (by
        intro t ht
        exact ⟨le_max_right _ _, max_le (by change t-d ≤ e; linarith [ht.2]) he₀⟩)
    exact ⟨_,(hf'.add hg').sub (LipschitzWith.const w).lipschitzOnWith⟩
  · have hne : ∀ᵐ t : ℝ ∂volume, t ≠ d := by rw [ae_iff]; simp
    have hshift := (measurePreserving_sub_right volume d).quasiMeasurePreserving.ae he'
    filter_upwards [he, hshift, hne] with t h₁ h₂ hn ht
    rcases lt_or_gt_of_ne hn with ht'|ht'
    · rw [ite_eq_left ht'.le, left _ ht'.le]
      apply (h₁ ⟨ht.1, ht'.le⟩).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds ht'] with s hs
      exact left s (le_of_lt hs)
    · rw [ite_eq_right ht'.not_ge, right _ ht'.le]
      have h₃ := h₂ ⟨sub_nonneg.mpr ht'.le, by linarith [ht.2]⟩
      have h₄ := h₃.scomp t ((hasDerivAt_id' t).sub_const d)
      rw [one_smul] at h₄
      apply h₄.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht'] with s hs
      exact right s (le_of_lt hs)

end Realizes

lemma bang_subset {T : ℝ} (hT : 0 ≤ T) : bangEndpoints X T ⊆ reachable X T := by
  rintro w ⟨p,u,h0,he,_,hs⟩
  exact ⟨T, ⟨hT,le_rfl⟩, p,u,h0,he,hs⟩

end ScalarSTLC
