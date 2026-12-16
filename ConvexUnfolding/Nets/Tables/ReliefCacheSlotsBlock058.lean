module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordMore
public import ConvexUnfolding.Nets.Tables.ReliefSlotTags
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
private theorem masked29696 : (List.range' 29696 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked29728 : (List.range' 29728 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked29760 : (List.range' 29760 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked29792 : (List.range' 29792 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked29824 : (List.range' 29824 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked29856 : (List.range' 29856 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked29888 : (List.range' 29888 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked29920 : (List.range' 29920 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked29952 : (List.range' 29952 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked29984 : (List.range' 29984 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked30016 : (List.range' 30016 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked30048 : (List.range' 30048 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked30080 : (List.range' 30080 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked30112 : (List.range' 30112 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked30144 : (List.range' 30144 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked30176 : (List.range' 30176 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel

theorem checkRegionReliefCacheSlots58 (a : Nat) (lo : 29696≤a) (hi : a<30208) : RecordCache.checkSlots a=true := by
  have full : (List.range' 29696 512).all RecordCache.recordTagMatches=true :=
    (checked_append 29696 256 256
      (checked_append 29696 128 128
      (checked_append 29696 64 64
      (checked_append 29696 32 32
      masked29696
      masked29728)
      (checked_append 29760 32 32
      masked29760
      masked29792))
      (checked_append 29824 64 64
      (checked_append 29824 32 32
      masked29824
      masked29856)
      (checked_append 29888 32 32
      masked29888
      masked29920)))
      (checked_append 29952 128 128
      (checked_append 29952 64 64
      (checked_append 29952 32 32
      masked29952
      masked29984)
      (checked_append 30016 32 32
      masked30016
      masked30048))
      (checked_append 30080 64 64
      (checked_append 30080 32 32
      masked30080
      masked30112)
      (checked_append 30144 32 32
      masked30144
      masked30176))))
  exact RecordCache.slots_of_tag a (List.all_eq_true.mp full a (List.mem_range'_1.mpr ⟨lo,hi⟩)) RecordCache.face_tags

end ConvexUnfolding.SectionK.ReliefPackets.Winding
