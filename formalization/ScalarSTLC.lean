module

public import ScalarSTLC.Audit
public import ScalarSTLC.Energy
public import ScalarSTLC.Wellposed

/-! §1 of the frozen paper. The base pair X is fixed before quantifying
over the order of the jet. The admissible set is independent of both pairs. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

theorem theorem_1_1 : Statement := by
  refine ⟨regular_X,base_STLC,bang_interior,?_,?_,?_⟩
  · intro k ε hk hε
    exact ⟨regular_Y hk ε,cutoff_pos k hε,fun _ ht => section_bound hε ht.2,
      not_STLC_Y k hε⟩
  · intro N k ε hk hε
    exact ⟨jet_Y hk ε,mixed_Y hk ε,not_STLC_Y k hε⟩
  · intro N
    let k := N/2+1
    have hk : 1 ≤ k := by unfold k; omega
    have hN : N < 2*k := by unfold k; omega
    exact ⟨k,rfl,hN,regular_Y hk 1,jet_Y hN 1,mixed_Y hN 1,
      ⟨cutoff k 1,cutoff_pos k one_pos,fun _ ht => section_bound one_pos ht.2⟩,
      not_STLC_Y k one_pos⟩

/-- The counterexample, without the names of the two explicit pairs. -/
theorem finite_jet_counterexample :
    ∃ F : Fields, Regular F ∧ STLC F ∧
      (∀ T : ℝ, 0 < T → (0 : E) ∈ interior (bangEndpoints F T)) ∧
      ∀ N : ℕ, ∃ G : Fields, Regular G ∧ G 1 = F 1 ∧ G 0 ≠ F 0 ∧
        SameJet N G F ∧ SameMixed N G F ∧
        (∃ T₀ > (0 : ℝ), ∀ T ∈ Ioc 0 T₀, Excludes G T) ∧ ¬ STLC G := by
  obtain ⟨hF,hc,hb,_,_,hn⟩ := theorem_1_1
  refine ⟨X,hF,hc,hb,fun N => ?_⟩
  obtain ⟨k,_,_,hg,hj,hm,hx,hs⟩ := hn N
  exact ⟨Y k 1,hg,rfl,different_drift k one_pos,hj,hm,hx,hs⟩

/-- Consequently no order at this fixed X can force controllability of
even just polynomial pairs by equality of mixed state derivatives. -/
theorem no_order_suffices :
    ¬ ∃ N : ℕ, ∀ G : Fields, Regular G → SameMixed N G X → STLC G := by
  rintro ⟨N,h⟩
  have hN : N < 2*(N/2+1) := by omega
  exact not_STLC_Y _ one_pos
    (h _ (regular_Y (by omega : 1 ≤ N/2+1) 1) (mixed_Y hN 1))


/-- Failure of the proposed transfer principle in the analytic class. -/
theorem no_analytic_order :
    ¬ ∃ N : ℕ, ∀ G : Fields, G 0 0 = 0 → (∀ j p, AnalyticAt ℝ (G j) p) →
      SameJet N G X → STLC G := by
  rintro ⟨N,h⟩
  let k := N / 2 + 1
  have hk : 1 ≤ k := by unfold k; omega
  have hd := regular_Y hk 1
  exact not_STLC_Y k one_pos
    (h _ hd.1 hd.2.2 (jet_Y (by unfold k; omega : N < 2*k) 1))

end ScalarSTLC
