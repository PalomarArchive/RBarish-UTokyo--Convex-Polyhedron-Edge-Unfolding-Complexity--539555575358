module
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transfer from checked integer velocity data to the actual contact record
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
open ConvexUnfolding.SectionK.WindingGap

theorem entry_gap_of_slots (i : Nat) (hslot : checkSlots i=true)
    (hf : checkFace (slotA i)=true) (hg : checkFace (slotB i)=true)
    (he : checkAngle (slotE i)=true) (ht : ∀ n∈entryIds i, checkTurn (entryTurnSlot i n)=true)
    (hsep : ∀ T : Nat, 1≤T → ∀ r, Reach (entryRow i).2.2 (entryRow i).2.1 r →
      separated (((entryRow i).1/2^900:Nat):Int) (r.1*(T:Int)+r.2)) : EntryGap i := by
  simp only [checkSlots,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hslot
  obtain ⟨⟨fa,fb,ea,ac,ar,bc,br,pc,ec⟩,terms⟩ := hslot
  have a := of_decide_eq_true hf
  have b := of_decide_eq_true hg
  have e := of_decide_eq_true he
  change face (faceCorner (slotA i)) (faceRoot (slotA i))=_ ∧ pointOf (faceCorner (slotA i))=_ at a
  change face (faceCorner (slotB i)) (faceRoot (slotB i))=_ ∧ pointOf (faceCorner (slotB i))=_ at b
  change 0<angleH (slotE i) ∧ contactDirection (angleCorner (slotE i))=_ at e
  rw [ac,ar] at a
  rw [bc,br,←pc] at b
  rw [ec] at e
  apply lattice_gap i (angleH (slotE i)) G (angleZ (slotE i))
    (velocityZ (faceVector (slotA i))) (velocityZ (faceVector (slotB i))) (entryTurn i) e.1
    (by decide +kernel) (a.2.trans b.2.symm) e.2 a.1 b.1 _ hsep
  intro n hn
  obtain ⟨bound,kp,kn⟩ := terms n hn
  have h := of_decide_eq_true (ht n hn)
  change turn (pointOf (pointRep (turnPoint (entryTurnSlot i n)))) (turnId (entryTurnSlot i n))=_ at h
  rw [a.2]
  rwa [kp,kn] at h

theorem entry_gap_of_checks (i : Nat) (hslot : checkSlots i=true)
    (hf : ∀ k, k<faceCount → checkFace k=true)
    (he : ∀ k, k<axisCount → checkAngle k=true)
    (ht : ∀ k, k<turnCount → checkTurn k=true)
    (hsep : ∀ T : Nat, 1≤T → ∀ r, Reach (entryRow i).2.2 (entryRow i).2.1 r →
      separated (((entryRow i).1/2^900:Nat):Int) (r.1*(T:Int)+r.2)) : EntryGap i := by
  have h := hslot
  simp only [checkSlots,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact entry_gap_of_slots i hslot (hf _ h.1.1) (hf _ h.1.2.1) (he _ h.1.2.2.1)
    (fun n hn => ht _ (h.2 n hn).1) hsep

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.entry_gap_of_checks
