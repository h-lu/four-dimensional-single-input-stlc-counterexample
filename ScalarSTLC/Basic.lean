/-
Adapted for the one-input system from Haibo Lu's four-dimensional STLC
formalization (Apache-2.0). See SOURCES.md and THIRD-PARTY-APACHE-2.0.txt.
-/
module

public import ScalarSTLC.Model
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

@[simp] lemma vec_x (x c y z : ℝ) : vec x c y z 0 = x := rfl
@[simp] lemma vec_c (x c y z : ℝ) : vec x c y z 1 = c := rfl
@[simp] lemma vec_y (x c y z : ℝ) : vec x c y z 2 = y := rfl
@[simp] lemma vec_z (x c y z : ℝ) : vec x c y z 3 = z := rfl

@[simp] lemma vec_zero : vec 0 0 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

@[simp] lemma vec_eta (p : E) : vec (p 0) (p 1) (p 2) (p 3) = p := by
  ext i
  fin_cases i <;> rfl

lemma eq_vec (p : E) : p = vec (p 0) (p 1) (p 2) (p 3) := (vec_eta p).symm

theorem equations (p : E) (u : ℝ) :
    rhs X p u = vec u ((1-u)*p 0) (θ u*p 0*p 1)
      (θ u*q (p 0) (p 1) (p 2)^2 - (p 0)^2*(p 2)^2) := by
  ext i
  fin_cases i <;> simp [rhs, X, X₀, X₁, θ] <;> ring

theorem perturbation (p : E) (u : ℝ) (k : ℕ) (ε : ℝ) :
    rhs (Y k ε) p u = vec u ((1-u)*p 0) (θ u*p 0*p 1)
      (θ u*q (p 0) (p 1) (p 2)^2 - (p 0)^2*(p 2)^2 + ε*(p 0)^(2*k)) := by
  ext i
  fin_cases i <;> simp [rhs, Y, X₀, X₁, ez, θ] <;> ring

def proj (i : Fin 4) : E →L[ℝ] ℝ := EuclideanSpace.proj i

lemma expand (z : E) :
    z 0 • coordVec 0 + z 1 • coordVec 1 + z 2 • coordVec 2 + z 3 • coordVec 3 = z := by
  ext i
  fin_cases i <;> simp [coordVec]

lemma coords_deriv {p : ℝ → E} {v : E} {t : ℝ} :
    HasDerivAt p v t ↔ ∀ i, HasDerivAt (fun r => p r i) (v i) t := by
  constructor
  · exact fun h i => (proj i).hasFDerivAt.comp_hasDerivAt t h
  intro h
  have hi (i : Fin 4) := (h i).smul_const (coordVec i)
  have hd := (((hi 0).add (hi 1)).add (hi 2)).add (hi 3)
  rw [expand] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall (fun r => (expand (p r)).symm))

lemma vec_deriv {x c y z : ℝ → ℝ} {a b d e t : ℝ}
    (hx : HasDerivAt x a t) (hc : HasDerivAt c b t)
    (hy : HasDerivAt y d t) (hz : HasDerivAt z e t) :
    HasDerivAt (fun s => vec (x s) (c s) (y s) (z s)) (vec a b d e) t := by
  apply coords_deriv.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hc
  · exact hy
  · exact hz

lemma coords_analytic {f : E → E} {x : E}
    (h : ∀ i, AnalyticAt ℝ (fun p => f p i) x) : AnalyticAt ℝ f x := by
  have hi (i : Fin 4) : AnalyticAt ℝ (fun p => f p i • coordVec i) x :=
    (h i).fun_smul analyticAt_const
  have ha := (((hi 0).fun_add (hi 1)).fun_add (hi 2)).fun_add (hi 3)
  simpa only [expand] using ha

end ScalarSTLC
