module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordMore
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData
public import ConvexUnfolding.Nets.Tables.ReliefFaceLinkInt
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
private theorem links5248 : (List.range' 5248 6).all RecordCache.integerFaceLink=true := by rw [← RecordCache.Fast.faceLinkF_eq]; decide +kernel

theorem checkedIntegerFaces41 (a : Nat) (lo : 5248≤a) (hi : a<5254) : RecordCache.integerFaceLink a=true := by
  have hs : (List.range' 5248 6).all RecordCache.integerFaceLink=true :=
    links5248
  exact List.all_eq_true.mp hs a (List.mem_range'_1.mpr ⟨lo,hi⟩)

end ConvexUnfolding.SectionK.ReliefPackets.Winding
