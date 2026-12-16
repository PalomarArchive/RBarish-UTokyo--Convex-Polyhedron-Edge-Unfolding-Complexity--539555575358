module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordMore
public import ConvexUnfolding.Nets.Tables.ReliefSlotTags
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
private theorem masked27648 : (List.range' 27648 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked27680 : (List.range' 27680 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked27712 : (List.range' 27712 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked27744 : (List.range' 27744 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked27776 : (List.range' 27776 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked27808 : (List.range' 27808 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked27840 : (List.range' 27840 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked27872 : (List.range' 27872 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked27904 : (List.range' 27904 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked27936 : (List.range' 27936 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked27968 : (List.range' 27968 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked28000 : (List.range' 28000 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked28032 : (List.range' 28032 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked28064 : (List.range' 28064 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked28096 : (List.range' 28096 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked28128 : (List.range' 28128 32).all RecordCache.recordTagMatches=true := by rw [← RecordCache.Fast.recordTagF_eq]; decide +kernel

theorem checkRegionReliefCacheSlots54 (a : Nat) (lo : 27648≤a) (hi : a<28160) : RecordCache.checkSlots a=true := by
  have full : (List.range' 27648 512).all RecordCache.recordTagMatches=true :=
    (checked_append 27648 256 256
      (checked_append 27648 128 128
      (checked_append 27648 64 64
      (checked_append 27648 32 32
      masked27648
      masked27680)
      (checked_append 27712 32 32
      masked27712
      masked27744))
      (checked_append 27776 64 64
      (checked_append 27776 32 32
      masked27776
      masked27808)
      (checked_append 27840 32 32
      masked27840
      masked27872)))
      (checked_append 27904 128 128
      (checked_append 27904 64 64
      (checked_append 27904 32 32
      masked27904
      masked27936)
      (checked_append 27968 32 32
      masked27968
      masked28000))
      (checked_append 28032 64 64
      (checked_append 28032 32 32
      masked28032
      masked28064)
      (checked_append 28096 32 32
      masked28096
      masked28128))))
  exact RecordCache.slots_of_tag a (List.all_eq_true.mp full a (List.mem_range'_1.mpr ⟨lo,hi⟩)) RecordCache.face_tags

end ConvexUnfolding.SectionK.ReliefPackets.Winding
