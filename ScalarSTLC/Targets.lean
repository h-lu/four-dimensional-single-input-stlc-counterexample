module

public import ScalarSTLC.Steering

/-! Exact steering. We keep a zero-duration triangle for the unused sign
to make continuity of the output and time immediate at changes of sign. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Steering
open Real

lemma sq_pair (v : ℝ) :
    (√v)^2 - (√(-v))^2 = v ∧ (√v)^4 - (√(-v))^4 = v*|v| := by
  rw [show 4 = 2*2 by rfl, pow_mul, pow_mul]
  rcases le_total 0 v with hv|hv
  · rw [sq_sqrt hv,sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hv),abs_of_nonneg hv]
    constructor <;> ring
  · rw [sq_sqrt (neg_nonneg.mpr hv),sqrt_eq_zero_of_nonpos hv,abs_of_nonpos hv]
    constructor <;> ring

lemma signed_root (v : ℝ) : (√(-v) - √v) * |√(-v) - √v| = -v := by
  rcases le_total 0 v with hv|hv
  · rw [sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hv), zero_sub, abs_neg,
      abs_of_nonneg (sqrt_nonneg _), neg_mul, ← sq, sq_sqrt hv]
  · rw [sqrt_eq_zero_of_nonpos hv, sub_zero, abs_of_nonneg (sqrt_nonneg _), ← sq,
      sq_sqrt (neg_nonneg.mpr hv)]

namespace Plan

variable {r s v x : E → ℝ}

lemma triangle (h : Plan 0 r s) (hv : Small v) :
    Plan 0 (fun p => r p+v p) (fun p => s p+v p*|v p|/2) := by
  have hp : Small (fun p => √(v p)) := ⟨hv.cont.sqrt,by simp [hv.zero]⟩
  have hn : Small (fun p => √(-v p)) := ⟨hv.cont.neg.sqrt,by simp [hv.zero]⟩
  have g := (h.positive hp (fun _ => sqrt_nonneg _)).negative hn (fun _ => sqrt_nonneg _)
  apply g.congr (fun _ => rfl)
  · intro p
    linarith only [(sq_pair (v p)).1]
  · intro p
    linarith only [(sq_pair (v p)).2]

lemma adjust (h : Plan 0 r s) (hv : Small v) :
    Plan 0 r (fun p => s p+v p) := by
  let w := fun p => √(-v p) - √(v p)
  have hw : Small w := ⟨hv.cont.neg.sqrt.sub hv.cont.sqrt,by simp [w,hv.zero]⟩
  have hd : Small (fun p => -2*w p) :=
    ⟨continuous_const.mul hw.cont,by simp [hw.zero]⟩
  have g := ((h.triangle hw).triangle hw).triangle hd
  apply g.congr (fun _ => rfl)
  · intro p; ring
  · intro p
    have he : w p * |w p| = -v p := signed_root _
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [he]

lemma pair (hr : Small r) (hs : Small s) : Plan 0 r s := by
  let v := fun p => s p-r p*|r p|/2
  have hv : Small v := ⟨hs.cont.sub ((hr.cont.mul hr.cont.abs).div_const 2),
    by simp [v,hr.zero,hs.zero]⟩
  have g := (origin.triangle hr).adjust hv
  apply g.congr (fun _ => rfl)
  · intro p; simp
  · intro p; simp [v]

lemma ramp (h : Plan 0 r s) (hx : Small x) :
    Plan x (fun p => r p + x p*|x p|/2) (fun p => s p + x p^3*|x p|/4) := by
  have hm : Small (fun p => max (x p) 0) :=
    ⟨hx.cont.max continuous_const,by simp [hx.zero]⟩
  have g := (h.goUp hm (fun _ => le_max_right _ _)).goDown hx (fun _ => le_max_left _ _)
  apply g.congr (fun _ => rfl)
  · intro p
    rcases le_total 0 (x p) with hp|hp
    · simp [max_eq_left hp,abs_of_nonneg hp]; ring
    · simp [max_eq_right hp,abs_of_nonpos hp]; ring
  · intro p
    rcases le_total 0 (x p) with hp|hp
    · simp [max_eq_left hp,abs_of_nonneg hp]; ring
    · simp [max_eq_right hp,abs_of_nonpos hp]; ring

lemma steer (hx : Small x) (hr : Small r) (hs : Small s) : Plan x r s := by
  have cx := hx.cont
  have cr := hr.cont
  have cs := hs.cont
  have hr' : Small (fun p => r p - x p*|x p|/2) :=
    ⟨by fun_prop,by simp [hr.zero,hx.zero]⟩
  have hs' : Small (fun p => s p - x p^3*|x p|/4) :=
    ⟨by fun_prop,by simp [hs.zero,hx.zero]⟩
  apply ((pair hr' hs').ramp hx).congr (fun _ => rfl) <;> intro p <;> ring

end Plan

def R (p : E) := p 1 + p 0^2/2
def S (p : E) := R p^2 - p 1^2/2 - 2*p 2

theorem targets : ∃ d H : E → ℝ, Small d ∧ Small H ∧
    ∀ p, Run (d p) 0 (vec (p 0) (p 1) (p 2) (H p)) := by
  have hx : Small (fun p => p 0) := ⟨(proj 0).continuous,rfl⟩
  have hr : Small R := ⟨by unfold R; fun_prop,by simp [R]⟩
  have hs : Small S := ⟨by unfold S R; fun_prop,by simp [R,S]⟩
  obtain ⟨d,H,hd,hh,hp⟩ := (Plan.steer hx hr hs).paths
  refine ⟨d,H,hd,hh,fun p => (hp p).cast rfl rfl ?_⟩
  unfold moments Yc C S R
  ring_nf

end Steering
end ScalarSTLC
