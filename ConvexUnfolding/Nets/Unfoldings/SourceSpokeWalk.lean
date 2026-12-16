module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Summing field increments around an active source root

One crossed cut pays a full row reserve. In the other case every crossed
spoke is an actual retained hinge.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionG.SourcePatchDual

theorem telescope_positive (F : Nat → Rat) (keep : Nat → Bool) (d : Rat) (hd : 0≤d)
    (a n : Nat) (step : ∀ k, a≤k → k<a+n →
      if keep k then F k-F (k+1)=0 else d≤F k-F (k+1)) :
    (∀ k, a≤k → k<a+n → keep k=true) ∨ d≤F a-F (a+n) := by
  induction n with
  | zero => left; intro i hl hu; omega
  | succ n ih =>
    have h := step (a+n) (by omega) (by omega)
    have prior := ih (fun k hl hu => step k hl (by omega))
    cases hk : keep (a+n) with
    | true =>
      simp only [hk,ite_true] at h
      rcases prior with hp|hp
      · left
        intro i hl hu
        by_cases hi : i=a+n
        · exact hi ▸ hk
        · exact hp i hl (by omega)
      · right
        change d≤F a-F (a+n+1)
        grind
    | false =>
      simp only [hk,Bool.false_eq_true,ite_false] at h
      right
      change d≤F a-F (a+n+1)
      rcases prior with hp|hp
      · have zero_sum (j : Nat) (hj : j≤n) : F a=F (a+j) := by
          induction j with
          | zero => simp
          | succ j ihj =>
            have hj' := ihj (by omega)
            have hs := step (a+j) (by omega) (by omega)
            rw [hp (a+j) (by omega) (by omega)] at hs
            change F (a+j)-F (a+j+1)=0 at hs
            grind
        rw [zero_sum n (by omega)]
        exact h
      · grind

theorem walk_rows (N r : Nat) (hr : r<2) (q : Point Rat) (u : Nat → Nat → Point Rat)
    (rest : Nat → Nat → Nat) (keep : Nat → Bool) (budget : Rat) (hd : 0≤budget)
    (step : ∀ i, i<N →
      let D := det q (sub (u (ConvexUnfolding.SectionI.Fib.DS.lfP N rest r (285+i)) r)
        (u (ConvexUnfolding.SectionI.Fib.DS.lfP N rest (285+i) r) r))
      if keep i then D=0 else budget≤D) (a b : Nat) (hab : a≤b) (hb : b≤N) :
    (∀ k, a≤k → k<b → keep k=true) ∨
      budget≤rootSign r*det q (sub (u (sideFace N r a) r) (u (sideFace N r b) r)) := by
  let F := fun i => rootSign r*det q (u (sideFace N r i) r)
  have diff (i j : Nat) : F i-F j=rootSign r*det q (sub (u (sideFace N r i) r) (u (sideFace N r j) r)) := by
    simp only [F,det,sub]; grind
  have key := telescope_positive F keep budget hd a (b-a) (by
    intro k hl hu
    have hk : k<N := by omega
    rw [diff,signed_step N r k hr hk rest q u]
    exact step k hk)
  rw [show a+(b-a)=b by omega,diff] at key
  exact key

#print axioms walk_rows
end ConvexUnfolding.SectionK.SourceSpokes
