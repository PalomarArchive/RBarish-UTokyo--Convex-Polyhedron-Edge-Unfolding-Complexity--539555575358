module
public import ConvexUnfolding.Nets.Obstruction.MarkedFan
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Reversal of a marked checker-record fan
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open ConvexUnfolding.MaskAdapter ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionG.ReachTools ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ

theorem reverse_fan (m : Mesh) (M : List Bool) (i j : Nat) (h : FwdB2.FanT m M i j) : FwdB2.FanT m M j i := by
  obtain ⟨l,v,h0,hl,_,hc,hall⟩ := h
  let C := fun n => n<CT.trF m M ∧ FwdB.SCorner v (DeterministicTreeChecker.face (CT.trIn m M) n)
  let R := fun a b => FwdB2.JoinedT m M a b ∧ C a ∧ C b
  have go (t : List Nat) (a : Nat) (he : (a::t).getLast?=some j)
      (hch : FwdB2.FanChainT m M (a::t)) (hC : ∀ n∈a::t, C n) : Reach R j a := by
    induction t generalizing a with
    | nil => have eq : a=j := Option.some.inj he; subst a; exact .refl
    | cons b t ih =>
      have prev := ih b (by simpa using he) hch.2 (fun n hn => hC n (List.mem_cons_of_mem _ hn))
      exact reach_trans prev (reach_single ⟨Or.comm.mp hch.1,hC b (by simp),hC a (by simp)⟩)
  cases l with
  | nil => simp at h0
  | cons a t =>
    have eq : a=i := Option.some.inj h0
    subst a
    exact FanGlue.fan_from_walk m M v j i (hall j (List.mem_of_getLast? hl)) (go t i hl hc hall)

#print axioms reverse_fan
end ConvexUnfolding.SectionK.SourceSpokes
