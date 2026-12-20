/-
Adapted for the one-input system from Haibo Lu's four-dimensional STLC
formalization (Apache-2.0). See SOURCES.md and THIRD-PARTY-APACHE-2.0.txt.
-/
module

public import ScalarSTLC.Coverage
public import ScalarSTLC.Exclusion
public import ScalarSTLC.Paper

/-! Check the proof against the second, direct formulation of the dynamics.
The Euclidean ball calculation adapts the released two-input Audit.lean. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

theorem Bang.finitelySwitched {d : ℝ} {u : ℝ → ℝ} (hu : Bang d u) :
    Paper.finitelySwitched u := by
  induction hu with
  | plus | minus => exact ⟨∅,finite_empty,fun _ _ _ _ => rfl⟩
  | @join d e u v _ _ ih jh =>
    obtain ⟨a,ha,h₁⟩ := ih
    obtain ⟨b,hb,h₂⟩ := jh
    let c := (fun r => d+r) '' b
    refine ⟨insert d (a ∪ c), (ha.union (hb.image _)).insert d, ?_⟩
    intro s t hst hcuts
    dsimp only
    by_cases ht : t ≤ d
    · rw [ite_eq_left (hst.trans ht), ite_eq_left ht]
      exact h₁ s t hst (fun r hr hra => hcuts r hr (Or.inr (Or.inl hra)))
    · have hs : ¬ s ≤ d := fun hsd => hcuts d ⟨hsd,lt_of_not_ge ht⟩ (Or.inl rfl)
      rw [ite_eq_right hs,ite_eq_right ht]
      apply h₂ (s-d) (t-d) (by linarith)
      rintro r ⟨hr,hr'⟩ hrb
      exact hcuts (d+r) ⟨by linarith,by linarith⟩
        (Or.inr (Or.inr (mem_image_of_mem (fun r => d+r) hrb)))

namespace Paper

theorem ball_iff (p : State) {ρ : ℝ} (hρ : 0 < ρ) :
    p ∈ Metric.ball (0 : State) ρ ↔
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 < ρ ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg p) hρ.le,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

theorem velocity_X (p : State) (u : ℝ) :
    rhs X p u = velocity (fun _ => 0) p u := by
  rw [equations]
  simp only [velocity,add_zero]
  rfl

theorem velocity_Y (p : State) (u : ℝ) (k : ℕ) (ε : ℝ) :
    rhs (Y k ε) p u = velocity (fun x => ε*x^(2*k)) p u :=
  perturbation p u k ε

theorem check_cover : cover := by
  intro T hT
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (bang_interior T hT))
  refine ⟨ρ,hρ,?_⟩
  intro w hw
  obtain ⟨p,u,h0,he,hbang,hac,_,hd⟩ := hb ((ball_iff w hρ).mpr hw)
  refine ⟨u,p,hbang.measurable,hbang.values,hbang.finitelySwitched,⟨h0,hac,?_⟩,he⟩
  filter_upwards [hd] with t ht
  exact ht.congr_deriv (velocity_X _ _)

theorem check_exclude : exclude := by
  intro k ε T _ hε _ ht τ hτ u p hu hb hp hx
  have h : Solves (Y k ε) τ p u := by
    refine ⟨hp.2.1,⟨hu.nullMeasurable,?_⟩,?_⟩
    · filter_upwards [hb] with s hs
      exact abs_le.mp hs
    · filter_upwards [hp.2.2] with s hs
      exact hs.congr_deriv (velocity_Y _ _ _ _).symm
  exact section_bound (k := k) (T := T) hε ht
    (a := p τ) ⟨⟨τ,hτ,p,u,hp.1,rfl,h⟩,hx⟩

theorem check : cover ∧ exclude := ⟨check_cover,check_exclude⟩

end Paper
end ScalarSTLC
