import ScalarSTLC

/-! Companion to CORRESPONDENCE.md. Use Go to Definition on any name.
This file is a consumer of the finished library. -/

-- §1. Main statements and the direct formulation
#check ScalarSTLC.Statement
#check ScalarSTLC.theorem_1_1
#check ScalarSTLC.finite_jet_counterexample
#check ScalarSTLC.Paper.cover
#check ScalarSTLC.Paper.exclude
#check ScalarSTLC.Paper.check

-- §1. State space, one scalar control and reachability
#check ScalarSTLC.E
#check ScalarSTLC.Fields
#check ScalarSTLC.rhs
#check ScalarSTLC.Admissible
#check ScalarSTLC.Solves
#check ScalarSTLC.reachable
#check ScalarSTLC.Bang
#check ScalarSTLC.bangEndpoints
#check ScalarSTLC.cutoff
#check ScalarSTLC.Excludes
#check ScalarSTLC.STLC

-- §1. Vector fields and polynomial certificates
#check ScalarSTLC.X
#check ScalarSTLC.X₀
#check ScalarSTLC.X₁
#check ScalarSTLC.Y
#check ScalarSTLC.equations
#check ScalarSTLC.perturbation
#check ScalarSTLC.Paper.velocity_X
#check ScalarSTLC.Paper.velocity_Y
#check ScalarSTLC.polynomial_X
#check ScalarSTLC.polynomial_Y
#check ScalarSTLC.PolynomialFields
#check ScalarSTLC.Regular
#check ScalarSTLC.PolynomialFields.analytic
#check ScalarSTLC.regular_X
#check ScalarSTLC.regular_Y

-- §1. Exact time and well-posedness
#check ScalarSTLC.Solves.coord_lipschitz
#check ScalarSTLC.reachable_exact
#check ScalarSTLC.Regular.exact_time
#check ScalarSTLC.wellPosed_X
#check ScalarSTLC.wellPosed_Y

-- §1. Theorem 1.1, neighborhood and exclusion
#check ScalarSTLC.bang_interior
#check ScalarSTLC.reachable_interior
#check ScalarSTLC.base_STLC
#check ScalarSTLC.Paper.check_cover
#check ScalarSTLC.Paper.ball_iff
#check ScalarSTLC.Bang.finitelySwitched
#check ScalarSTLC.cutoff_pos
#check ScalarSTLC.section_bound
#check ScalarSTLC.negative_axis_missing
#check ScalarSTLC.not_STLC_Y
#check ScalarSTLC.Paper.check_exclude

-- §1. Jets and the first nonvanishing difference
#check ScalarSTLC.SameJet
#check ScalarSTLC.SameMixed
#check ScalarSTLC.mixed
#check ScalarSTLC.jet_Y
#check ScalarSTLC.mixed_eq
#check ScalarSTLC.mixed_Y
#check ScalarSTLC.jet_iff
#check ScalarSTLC.mixed_iff
#check ScalarSTLC.exact_degree
#check ScalarSTLC.first_discrepancy
#check ScalarSTLC.different_drift
#check ScalarSTLC.no_order_suffices
#check ScalarSTLC.no_analytic_order

-- §2. Finite controls, trajectories and operations
#check ScalarSTLC.Bang.measurable
#check ScalarSTLC.Bang.admissible
#check ScalarSTLC.Realizes.trans
#check ScalarSTLC.Run.realizes
#check ScalarSTLC.Run.reverse
#check ScalarSTLC.Run.translate
#check ScalarSTLC.Run.double
#check ScalarSTLC.Run.pad
#check ScalarSTLC.Run.fill

-- §2. Dilation and the startup word
#check ScalarSTLC.Scaled.Witness
#check ScalarSTLC.Scaled.start
#check ScalarSTLC.Scaled.Witness.close

-- §2. Logarithmic profile and estimates
#check ScalarSTLC.Profile.A
#check ScalarSTLC.Profile.B
#check ScalarSTLC.Profile.curve_deriv
#check ScalarSTLC.Profile.curve_start
#check ScalarSTLC.Profile.cancel
#check ScalarSTLC.Profile.cost_bound
#check ScalarSTLC.Profile.total_bound
#check ScalarSTLC.Profile.time_bound
#check ScalarSTLC.Profile.return_bound
#check ScalarSTLC.Profile.curve_good

-- §2. Tangency, closure and a genuine finite word
#check ScalarSTLC.follows_closure
#check ScalarSTLC.Scaled.words
#check ScalarSTLC.Scaled.step_closed
#check ScalarSTLC.Scaled.step_deriv
#check ScalarSTLC.Scaled.approximate
#check ScalarSTLC.Profile.curve_closure
#check ScalarSTLC.Profile.good_open
#check ScalarSTLC.Profile.finite_good

-- §2. Loops of either sign
#check ScalarSTLC.Loops.negative
#check ScalarSTLC.Loops.positive_word
#check ScalarSTLC.Loops.positive
#check ScalarSTLC.Loops.interval

-- §2. Moments and steering
#check ScalarSTLC.Steering.up
#check ScalarSTLC.Steering.down
#check ScalarSTLC.Steering.Plan
#check ScalarSTLC.Steering.Plan.triangle
#check ScalarSTLC.Steering.Plan.adjust
#check ScalarSTLC.Steering.Plan.ramp
#check ScalarSTLC.Steering.Plan.steer
#check ScalarSTLC.Steering.targets

-- §2. Exact-time neighborhood and two-point connection
#check ScalarSTLC.run_near
#check ScalarSTLC.two_points

-- §3. Arbitrary admissible solutions and the peak
#check ScalarSTLC.Motion.ofSolves
#check ScalarSTLC.Motion.dx
#check ScalarSTLC.Motion.c_bound
#check ScalarSTLC.Motion.peak

-- §3. Weight and pointwise density
#check ScalarSTLC.Weight.U_bounds
#check ScalarSTLC.Weight.F_deriv
#check ScalarSTLC.Weight.density

-- §3. Integrated smooth barrier
#check ScalarSTLC.Motion.lift_ac
#check ScalarSTLC.Motion.lift_rate
#check ScalarSTLC.Motion.integrated
#check ScalarSTLC.smooth_barrier

-- §3. Peak comparison and the cutoff
#check ScalarSTLC.Motion.lift_compare
#check ScalarSTLC.Motion.peak_inequality
#check ScalarSTLC.Motion.flat
#check ScalarSTLC.Weight.exp_bound
#check ScalarSTLC.Weight.loss
#check ScalarSTLC.Motion.quantitative
#check ScalarSTLC.cutoff_bound
#check ScalarSTLC.Motion.nonnegative
#check ScalarSTLC.Motion.strict_if_moved

-- Mathlib terminology
#check MeasureTheory.NullMeasurable
#check AEMeasurable
#check AEMeasurable.nullMeasurable
#check MvPolynomial
#check abs_le
