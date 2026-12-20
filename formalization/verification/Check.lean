import ScalarSTLC

/-! External consumer. No declaration from this file enters the library. -/
open ScalarSTLC Set MeasureTheory
example : Statement := theorem_1_1
example (T : ℝ) (h : 0 < T) : (0 : E) ∈ interior (bangEndpoints X T) :=
  bang_interior T h

example : ScalarSTLC.Paper.cover ∧ ScalarSTLC.Paper.exclude := ScalarSTLC.Paper.check

#check ScalarSTLC.theorem_1_1
#check ScalarSTLC.finite_jet_counterexample
#check ScalarSTLC.no_analytic_order
#check ScalarSTLC.wellPosed_X
#check ScalarSTLC.wellPosed_Y
#check ScalarSTLC.Regular.exact_time
#check ScalarSTLC.two_points
#check ScalarSTLC.negative_axis_missing
#check ScalarSTLC.smooth_barrier
#check ScalarSTLC.first_discrepancy
#check ScalarSTLC.mixed_iff
#check ScalarSTLC.jet_iff
#check ScalarSTLC.Paper.check
#print ScalarSTLC.Paper.velocity
#print ScalarSTLC.Paper.trajectory
#print ScalarSTLC.Paper.finitelySwitched
#print ScalarSTLC.Paper.cover
#print ScalarSTLC.Paper.exclude
#print ScalarSTLC.Statement
#print ScalarSTLC.Regular
#print ScalarSTLC.PolynomialFields
#print ScalarSTLC.X
#print ScalarSTLC.X₀
#print ScalarSTLC.X₁
#print ScalarSTLC.Y
#print ScalarSTLC.Admissible
#print ScalarSTLC.Solves
#print ScalarSTLC.Bang
#print ScalarSTLC.bangEndpoints
#print ScalarSTLC.reachable
#print ScalarSTLC.STLC
#print ScalarSTLC.SameJet
#print ScalarSTLC.mixed
#print ScalarSTLC.SameMixed
#print ScalarSTLC.WellPosed
#print ScalarSTLC.Excludes
#print ScalarSTLC.cutoff

#print axioms ScalarSTLC.theorem_1_1
#print axioms ScalarSTLC.finite_jet_counterexample
#print axioms ScalarSTLC.no_order_suffices
#print axioms ScalarSTLC.equations
#print axioms ScalarSTLC.perturbation
#print axioms ScalarSTLC.regular_X
#print axioms ScalarSTLC.regular_Y
#print axioms ScalarSTLC.jet_Y
#print axioms ScalarSTLC.mixed_Y
#print axioms ScalarSTLC.follows_closure
#print axioms ScalarSTLC.Profile.finite_good
#print axioms ScalarSTLC.Loops.interval
#print axioms ScalarSTLC.Steering.targets
#print axioms ScalarSTLC.bang_interior
#print axioms ScalarSTLC.two_points
#print axioms ScalarSTLC.reachable_interior
#print axioms ScalarSTLC.base_STLC
#print axioms ScalarSTLC.Weight.density
#print axioms ScalarSTLC.Motion.quantitative
#print axioms ScalarSTLC.section_bound
#print axioms ScalarSTLC.negative_axis_missing
#print axioms ScalarSTLC.not_STLC_Y
#print axioms ScalarSTLC.exact_degree
#print axioms ScalarSTLC.first_discrepancy
#print axioms ScalarSTLC.jet_iff
#print axioms ScalarSTLC.mixed_iff
#print axioms ScalarSTLC.different_drift
#print axioms ScalarSTLC.no_analytic_order
#print axioms ScalarSTLC.wellPosed_X
#print axioms ScalarSTLC.wellPosed_Y
#print axioms ScalarSTLC.reachable_exact
#print axioms ScalarSTLC.Regular.exact_time
#print axioms ScalarSTLC.smooth_barrier
#print axioms ScalarSTLC.Motion.strict_if_moved
#print axioms ScalarSTLC.Paper.check_cover
#print axioms ScalarSTLC.Paper.check_exclude
#print axioms ScalarSTLC.Paper.check
