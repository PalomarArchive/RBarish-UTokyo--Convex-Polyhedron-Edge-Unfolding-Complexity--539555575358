module
public import ConvexUnfolding.Nets.Tables.ReliefEntryCacheChecks

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Reuse of equal integer contact records
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open RecordCache

def arithmeticKey (i : Nat) := (angleId (slotE i),faceVector (slotA i),faceVector (slotB i),
  facePoint (slotA i),entryIds i)

theorem same_integer_row (i j : Nat) (same : arithmeticKey i=arithmeticKey j) : entryRow i=entryRow j := by
  simp only [arithmeticKey,Prod.mk.injEq] at same
  obtain ⟨ha,hb,hc,hd,he⟩ := same
  unfold entryRow angleH angleZ entryTurn entryTurnSlot
  rw [ha,hb,hc,hd,he]

theorem cached_gap_of_same (i j : Nat) (same : arithmeticKey i=arithmeticKey j)
    (h : CachedGap j) : CachedGap i := by
  unfold CachedGap at *
  rwa [same_integer_row i j same]

#print axioms cached_gap_of_same
end ConvexUnfolding.SectionK.ReliefPackets.Winding
