module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordMore
public import ConvexUnfolding.Nets.Tables.ReliefCacheMasks
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
private theorem masked512 : (List.range' 512 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked544 : (List.range' 544 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked576 : (List.range' 576 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked608 : (List.range' 608 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked640 : (List.range' 640 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked672 : (List.range' 672 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked704 : (List.range' 704 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked736 : (List.range' 736 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked768 : (List.range' 768 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked800 : (List.range' 800 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked832 : (List.range' 832 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked864 : (List.range' 864 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked896 : (List.range' 896 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked928 : (List.range' 928 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked960 : (List.range' 960 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem masked992 : (List.range' 992 32).all RecordCache.maskSlots=true := by rw [← RecordCache.Fast.maskSlotsF_eq]; decide +kernel

theorem checkRegionReliefCacheSlots1 (a : Nat) (lo : 512≤a) (hi : a<1024) : RecordCache.checkSlots a=true := by
  have full : (List.range' 512 512).all RecordCache.maskSlots=true :=
    (RecordCache.slots_append 512 256 256
      (RecordCache.slots_append 512 128 128
      (RecordCache.slots_append 512 64 64
      (RecordCache.slots_append 512 32 32
      masked512
      masked544)
      (RecordCache.slots_append 576 32 32
      masked576
      masked608))
      (RecordCache.slots_append 640 64 64
      (RecordCache.slots_append 640 32 32
      masked640
      masked672)
      (RecordCache.slots_append 704 32 32
      masked704
      masked736)))
      (RecordCache.slots_append 768 128 128
      (RecordCache.slots_append 768 64 64
      (RecordCache.slots_append 768 32 32
      masked768
      masked800)
      (RecordCache.slots_append 832 32 32
      masked832
      masked864))
      (RecordCache.slots_append 896 64 64
      (RecordCache.slots_append 896 32 32
      masked896
      masked928)
      (RecordCache.slots_append 960 32 32
      masked960
      masked992))))
  exact RecordCache.slots_of_mask a (List.all_eq_true.mp full a (List.mem_range'_1.mpr ⟨lo,hi⟩))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
