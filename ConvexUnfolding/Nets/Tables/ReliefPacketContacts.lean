module
public import ConvexUnfolding.Nets.Tables.ReliefPacketRanks
public import ConvexUnfolding.Nets.Tables.ReliefPacketStrain
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasRank

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Equal contact corners carry the same birth response

Rank identification accounts for every reflected lower sheet and the
unreflected upper disk. The relief can only distinguish the protected
original vertex labels between 10 and 147.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)

theorem response_through_code (N j w : Nat) (hj : j<136) :
    reliefResponse j (sh N w)=reliefResponse j (activeCode w) := by
  by_cases hw : 10≤w ∧ w<148
  · rw [activeCode,ite_eq_left hw,sh_small (by omega)]
  · rw [activeCode,ite_eq_right hw]
    have hx : sh N w<10 ∨ 148≤sh N w := by
      unfold sh sourceShift
      split <;> omega
    rw [reliefResponse_off j hj _ (support_off j hj _ hx),
      reliefResponse_off j hj 0 (support_off j hj 0 (Or.inl (by decide)))]

theorem equal_corner_response (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (f g : Nat) (hf : f<1797) (hg : g<1797) (a b : Fin 3)
    (h : tableCorner P N e f a=tableCorner P N e g b) (j : Nat) (hj : j<136) :
    nominalHeight P (reliefResponse j) N e f a=nominalHeight P (reliefResponse j) N e g b := by
  obtain ⟨s,_,_,hs⟩ := table_corner_rank P N e hP hd f hf
  obtain ⟨t,_,_,ht⟩ := table_corner_rank P N e hP hd g hg
  obtain ⟨ha,hfa,hea⟩ := hs a
  obtain ⟨hb,hgb,heb⟩ := ht b
  have hr := equal_ranks _ _ hfa hgb (hea.symm.trans (h.trans heb))
  have hcode := (rank_activeCode s.val _ s.isLt (slot_label_bound ha) hfa).trans
    ((congrArg (fun i => activeCode (representative i%901)) hr).trans
      (rank_activeCode t.val _ t.isLt (slot_label_bound hb) hgb).symm)
  rw [nominal_height_template _ _ _ _ f hf,nominal_height_template _ _ _ _ g hg,
    response_through_code N j _ hj,response_through_code N j _ hj,hcode]

#print axioms equal_corner_response
end ConvexUnfolding.SectionK.ReliefPackets
