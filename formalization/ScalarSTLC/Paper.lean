module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Direct statement of the two dynamical assertions in §1

This specification imports no project code. It uses the four differential
equations, a Euclidean sum of squares, and a finite set of switching times.
There is no reference to concatenation constructors or cost accounting.
-/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace ScalarSTLC.Paper

abbrev State := EuclideanSpace ℝ (Fin 4)

def velocity (R : ℝ → ℝ) (p : State) (u : ℝ) : State :=
  let x := p 0
  let c := p 1
  let y := p 2
  WithLp.toLp 2 ![u, (1-u)*x, (1+u)/2*x*c,
    (1+u)/2*(2*x^2*c+y)^2 - x^2*y^2 + R x]

def trajectory (R : ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (p : ℝ → State) : Prop :=
  p 0 = 0 ∧ AbsolutelyContinuousOnInterval p 0 τ ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 τ), HasDerivAt p (velocity R (p t) (u t)) t

/-- A finite set of cuts. Each cut belongs to the piece on its left. -/
def finitelySwitched (u : ℝ → ℝ) : Prop :=
  ∃ cuts : Set ℝ, cuts.Finite ∧
    ∀ s t : ℝ, s ≤ t → (∀ r ∈ Ico s t, r ∉ cuts) → u s = u t

def cover : Prop :=
  ∀ T : ℝ, 0 < T → ∃ ρ > (0:ℝ), ∀ w : State,
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 < ρ ^ 2 →
      ∃ (u : ℝ → ℝ) (p : ℝ → State), Measurable u ∧
        (∀ t, u t = 1 ∨ u t = -1) ∧ finitelySwitched u ∧
        trajectory (fun _ => 0) T u p ∧ p T = w

def exclude : Prop :=
  ∀ (k : ℕ) (ε T : ℝ), 1 ≤ k → 0 < ε → 0 < T →
    T ≤ min (1/8) ((6*ε/((2*(k:ℝ)+1)*2^k*k.factorial))^((1:ℝ)/8)) →
    ∀ τ ∈ Icc 0 T, ∀ (u : ℝ → ℝ) (p : ℝ → State),
      AEMeasurable u (volume.restrict (Icc 0 τ)) →
      (∀ᵐ t ∂volume.restrict (Icc 0 τ), |u t| ≤ 1) →
      trajectory (fun x => ε*x^(2*k)) τ u p → p τ 0 = 0 → 0 ≤ p τ 3

end ScalarSTLC.Paper
