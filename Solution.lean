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

end ScalarSTLC
