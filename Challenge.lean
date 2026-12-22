/-
Adapted for the one-input system from Haibo Lu's four-dimensional STLC
formalization (Apache-2.0). See SOURCES.md and THIRD-PARTY-APACHE-2.0.txt.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Scalar input, four state variables

The definitions of the theorem depend only on Mathlib. The order of the coordinates
is x, c, y, z. The two vector fields have indices 0 (drift) and 1 (control).
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev Fields := Fin 2 → E → E

def vec (x c y z : ℝ) : E := WithLp.toLp 2 ![x,c,y,z]
def ez : E := vec 0 0 0 1

def q (x c y : ℝ) : ℝ := 2*x^2*c + y
def θ (u : ℝ) := (1+u)/2

def X₀ (p : E) : E :=
  vec 0 (p 0) (p 0 * p 1 / 2) (q (p 0) (p 1) (p 2) ^ 2 / 2 - p 0 ^ 2 * p 2 ^ 2)
def X₁ (p : E) : E :=
  vec 1 (-p 0) (p 0 * p 1 / 2) (q (p 0) (p 1) (p 2) ^ 2 / 2)
def X : Fields := ![X₀, X₁]
def Y (k : ℕ) (ε : ℝ) : Fields :=
  ![fun p => X₀ p + (p 0)^(2*k) • (ε • ez), X₁]

def rhs (F : Fields) (p : E) (u : ℝ) : E := F 0 p + u • F 1 p

def Admissible (T : ℝ) (u : ℝ → ℝ) : Prop :=
  NullMeasurable u (volume.restrict (Icc 0 T)) ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ Icc (-1 : ℝ) 1

/-- Vector Carathéodory equation on the time interval. -/
def Solves (F : Fields) (T : ℝ) (p : ℝ → E) (u : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval p 0 T ∧ Admissible T u ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt p (rhs F (p t) (u t)) t

def reachable (F : Fields) (T : ℝ) : Set E :=
  {w | ∃ τ ∈ Icc 0 T, ∃ (p : ℝ → E) (u : ℝ → ℝ),
    p 0 = 0 ∧ p τ = w ∧ Solves F τ p u}

def STLC (F : Fields) : Prop :=
  ∃ T₀ > (0 : ℝ), ∀ T ∈ Ioc 0 T₀, (0 : E) ∈ interior (reachable F T)

/-- A finite tree of constant pieces. Zero-length pieces are allowed.
Concatenation translates the second time variable by the length of the first piece. -/
inductive Bang : ℝ → (ℝ → ℝ) → Prop
  | plus {d : ℝ} : 0 ≤ d → Bang d (fun _ => 1)
  | minus {d : ℝ} : 0 ≤ d → Bang d (fun _ => -1)
  | join {d e : ℝ} {u v : ℝ → ℝ} : Bang d u → Bang e v →
      Bang (d+e) (fun t => if t ≤ d then u t else v (t-d))

def bangEndpoints (F : Fields) (T : ℝ) : Set E :=
  {w | ∃ (p : ℝ → E) (u : ℝ → ℝ), p 0 = 0 ∧ p T = w ∧ Bang T u ∧ Solves F T p u}

/-- Each coordinate really is an evaluation of a multivariate polynomial. -/
def PolynomialFields (F : Fields) : Prop :=
  ∀ j i, ∃ P : MvPolynomial (Fin 4) ℝ, ∀ p : E, MvPolynomial.eval (⇑p) P = F j p i

def Regular (F : Fields) : Prop :=
  F 0 0 = 0 ∧ PolynomialFields F ∧ ∀ j p, AnalyticAt ℝ (F j) p

def SameJet (N : ℕ) (G F : Fields) : Prop :=
  ∀ j, ∀ n : ℕ, n ≤ N → iteratedFDeriv ℝ n (G j) 0 = iteratedFDeriv ℝ n (F j) 0

def coordVec (i : Fin 4) : E := EuclideanSpace.single i 1

/-- Repeated and mixed coordinate derivatives, including order zero. -/
def mixed (n : ℕ) : (Fin n → Fin 4) → (E → E) → E → E :=
  Nat.rec (motive := fun m => (Fin m → Fin 4) → (E → E) → E → E)
    (fun _ f p => f p)
    (fun _ prev i f p => deriv (fun t : ℝ => prev (Fin.tail i) f (p + t • coordVec (i 0))) 0) n

def SameMixed (N : ℕ) (G F : Fields) : Prop :=
  ∀ j, ∀ n : ℕ, n ≤ N → ∀ i : Fin n → Fin 4, mixed n i (G j) 0 = mixed n i (F j) 0

def cutoff (k : ℕ) (ε : ℝ) : ℝ :=
  min (1 / 8) ((6 * ε / ((2 * (k : ℝ) + 1) * 2 ^ k * k.factorial)) ^ ((1 : ℝ) / 8))

def Excludes (F : Fields) (T : ℝ) : Prop :=
  reachable F T ∩ {p | p 0 = 0} ⊆ {p | 0 ≤ p 3}

/-- Frozen manuscript, Theorem 1.1 and its finite-order consequence. -/
def Statement : Prop :=
  Regular X ∧ STLC X ∧
  (∀ T : ℝ, 0 < T → (0 : E) ∈ interior (bangEndpoints X T)) ∧
  (∀ (k : ℕ) (ε : ℝ), 1 ≤ k → 0 < ε →
    Regular (Y k ε) ∧ 0 < cutoff k ε ∧
    (∀ T ∈ Ioc 0 (cutoff k ε), Excludes (Y k ε) T) ∧ ¬STLC (Y k ε)) ∧
  (∀ (N k : ℕ) (ε : ℝ), N < 2*k → 0 < ε →
    SameJet N (Y k ε) X ∧ SameMixed N (Y k ε) X ∧ ¬STLC (Y k ε)) ∧
  (∀ N : ℕ, ∃ k : ℕ, k = N / 2 + 1 ∧ N < 2*k ∧
    Regular (Y k 1) ∧ SameJet N (Y k 1) X ∧ SameMixed N (Y k 1) X ∧
    (∃ T₀ > (0 : ℝ), ∀ T ∈ Ioc 0 T₀, Excludes (Y k 1) T) ∧ ¬STLC (Y k 1))

/-- Theorem 1.1 of Haibo Lu, doi:10.5281/zenodo.25440404.
One fixed scalar-input polynomial pair is STLC, but it has an
arbitrarily high finite-jet match that fails STLC. -/
theorem theorem_1_1 : Statement := by
  sorry

end ScalarSTLC
