module
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeBinding
public import ConvexUnfolding.Nets.Tables.ReliefCacheFaceAll
public import ConvexUnfolding.Nets.Tables.ReliefCacheTurnAll
public import ConvexUnfolding.Nets.Tables.ReliefCacheAngleAll
public import ConvexUnfolding.Nets.Tables.ReliefCacheSlotsAll

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer cache input for every canonical entry
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
open ConvexUnfolding.SectionK.WindingGap

theorem entry_gap (i : Nat) (hi : i<caseCount)
    (hsep : ∀ T : Nat, 1≤T → ∀ r, Reach (entryRow i).2.2 (entryRow i).2.1 r →
      separated (((entryRow i).1/2^900:Nat):Int) (r.1*(T:Int)+r.2)) : EntryGap i :=
  entry_gap_of_checks i (reliefcacheslots_valid i hi) reliefcacheface_valid reliefcacheangle_valid reliefcacheturn_valid hsep

end ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache
#print axioms ConvexUnfolding.SectionK.ReliefPackets.Winding.RecordCache.entry_gap
