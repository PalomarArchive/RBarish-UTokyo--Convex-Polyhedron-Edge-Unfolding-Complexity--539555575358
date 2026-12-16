module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordMore
public import ConvexUnfolding.Nets.Tables.ReliefSlotTags
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
private theorem masked31232 : (List.range' 31232 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31264 : (List.range' 31264 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31296 : (List.range' 31296 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31328 : (List.range' 31328 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31360 : (List.range' 31360 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31392 : (List.range' 31392 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31424 : (List.range' 31424 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31456 : (List.range' 31456 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31488 : (List.range' 31488 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31520 : (List.range' 31520 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31552 : (List.range' 31552 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31584 : (List.range' 31584 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31616 : (List.range' 31616 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31648 : (List.range' 31648 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31680 : (List.range' 31680 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked31712 : (List.range' 31712 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel

theorem checkRegionReliefCacheSlots61 (a : Nat) (lo : 31232≤a) (hi : a<31744) : RecordCache.checkSlots a=true := by
  have full : (List.range' 31232 512).all RecordCache.recordTagMatches=true :=
    (checked_append 31232 256 256
      (checked_append 31232 128 128
      (checked_append 31232 64 64
      (checked_append 31232 32 32
      masked31232
      masked31264)
      (checked_append 31296 32 32
      masked31296
      masked31328))
      (checked_append 31360 64 64
      (checked_append 31360 32 32
      masked31360
      masked31392)
      (checked_append 31424 32 32
      masked31424
      masked31456)))
      (checked_append 31488 128 128
      (checked_append 31488 64 64
      (checked_append 31488 32 32
      masked31488
      masked31520)
      (checked_append 31552 32 32
      masked31552
      masked31584))
      (checked_append 31616 64 64
      (checked_append 31616 32 32
      masked31616
      masked31648)
      (checked_append 31680 32 32
      masked31680
      masked31712))))
  exact RecordCache.slots_of_tag a (List.all_eq_true.mp full a (List.mem_range'_1.mpr ⟨lo,hi⟩)) RecordCache.face_tags

end ConvexUnfolding.SectionK.ReliefPackets.Winding
