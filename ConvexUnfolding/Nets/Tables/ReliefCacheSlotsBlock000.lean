module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheslots0 : (List.range' 0 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots8 : (List.range' 8 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots16 : (List.range' 16 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots24 : (List.range' 24 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots32 : (List.range' 32 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots40 : (List.range' 40 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots48 : (List.range' 48 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots56 : (List.range' 56 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots64 : (List.range' 64 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots72 : (List.range' 72 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots80 : (List.range' 80 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots88 : (List.range' 88 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots96 : (List.range' 96 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots104 : (List.range' 104 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots112 : (List.range' 112 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots120 : (List.range' 120 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots128 : (List.range' 128 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots136 : (List.range' 136 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots144 : (List.range' 144 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots152 : (List.range' 152 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots160 : (List.range' 160 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots168 : (List.range' 168 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots176 : (List.range' 176 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots184 : (List.range' 184 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots192 : (List.range' 192 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots200 : (List.range' 200 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots208 : (List.range' 208 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots216 : (List.range' 216 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots224 : (List.range' 224 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots232 : (List.range' 232 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots240 : (List.range' 240 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots248 : (List.range' 248 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots256 : (List.range' 256 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots264 : (List.range' 264 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots272 : (List.range' 272 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots280 : (List.range' 280 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots288 : (List.range' 288 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots296 : (List.range' 296 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots304 : (List.range' 304 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots312 : (List.range' 312 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots320 : (List.range' 320 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots328 : (List.range' 328 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots336 : (List.range' 336 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots344 : (List.range' 344 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots352 : (List.range' 352 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots360 : (List.range' 360 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots368 : (List.range' 368 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots376 : (List.range' 376 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots384 : (List.range' 384 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots392 : (List.range' 392 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots400 : (List.range' 400 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots408 : (List.range' 408 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots416 : (List.range' 416 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots424 : (List.range' 424 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots432 : (List.range' 432 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots440 : (List.range' 440 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots448 : (List.range' 448 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots456 : (List.range' 456 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots464 : (List.range' 464 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots472 : (List.range' 472 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots480 : (List.range' 480 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots488 : (List.range' 488 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots496 : (List.range' 496 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheslots504 : (List.range' 504 8).all RecordCache.checkSlots=true := by rw [← RecordCache.Fast.checkSlotsF_eq]; decide +kernel
theorem checkRegionReliefCacheSlots0 (a : Nat) (lo : 0≤a) (hi : a<512) : RecordCache.checkSlots a=true := by
  by_cases s256 : a<256
  ·
    by_cases s128 : a<128
    ·
      by_cases s64 : a<64
      ·
        by_cases s32 : a<32
        ·
          by_cases s16 : a<16
          ·
            by_cases s8 : a<8
            ·
              exact List.all_eq_true.mp reliefcacheslots0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots8 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s24 : a<24
            ·
              exact List.all_eq_true.mp reliefcacheslots16 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots24 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s48 : a<48
          ·
            by_cases s40 : a<40
            ·
              exact List.all_eq_true.mp reliefcacheslots32 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots40 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s56 : a<56
            ·
              exact List.all_eq_true.mp reliefcacheslots48 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots56 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s96 : a<96
        ·
          by_cases s80 : a<80
          ·
            by_cases s72 : a<72
            ·
              exact List.all_eq_true.mp reliefcacheslots64 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots72 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s88 : a<88
            ·
              exact List.all_eq_true.mp reliefcacheslots80 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots88 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s112 : a<112
          ·
            by_cases s104 : a<104
            ·
              exact List.all_eq_true.mp reliefcacheslots96 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s120 : a<120
            ·
              exact List.all_eq_true.mp reliefcacheslots112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s192 : a<192
      ·
        by_cases s160 : a<160
        ·
          by_cases s144 : a<144
          ·
            by_cases s136 : a<136
            ·
              exact List.all_eq_true.mp reliefcacheslots128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots136 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s152 : a<152
            ·
              exact List.all_eq_true.mp reliefcacheslots144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots152 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s176 : a<176
          ·
            by_cases s168 : a<168
            ·
              exact List.all_eq_true.mp reliefcacheslots160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s184 : a<184
            ·
              exact List.all_eq_true.mp reliefcacheslots176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots184 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s224 : a<224
        ·
          by_cases s208 : a<208
          ·
            by_cases s200 : a<200
            ·
              exact List.all_eq_true.mp reliefcacheslots192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s216 : a<216
            ·
              exact List.all_eq_true.mp reliefcacheslots208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s240 : a<240
          ·
            by_cases s232 : a<232
            ·
              exact List.all_eq_true.mp reliefcacheslots224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots232 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s248 : a<248
            ·
              exact List.all_eq_true.mp reliefcacheslots240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots248 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s384 : a<384
    ·
      by_cases s320 : a<320
      ·
        by_cases s288 : a<288
        ·
          by_cases s272 : a<272
          ·
            by_cases s264 : a<264
            ·
              exact List.all_eq_true.mp reliefcacheslots256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s280 : a<280
            ·
              exact List.all_eq_true.mp reliefcacheslots272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s304 : a<304
          ·
            by_cases s296 : a<296
            ·
              exact List.all_eq_true.mp reliefcacheslots288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots296 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s312 : a<312
            ·
              exact List.all_eq_true.mp reliefcacheslots304 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s352 : a<352
        ·
          by_cases s336 : a<336
          ·
            by_cases s328 : a<328
            ·
              exact List.all_eq_true.mp reliefcacheslots320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots328 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s344 : a<344
            ·
              exact List.all_eq_true.mp reliefcacheslots336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s368 : a<368
          ·
            by_cases s360 : a<360
            ·
              exact List.all_eq_true.mp reliefcacheslots352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s376 : a<376
            ·
              exact List.all_eq_true.mp reliefcacheslots368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s448 : a<448
      ·
        by_cases s416 : a<416
        ·
          by_cases s400 : a<400
          ·
            by_cases s392 : a<392
            ·
              exact List.all_eq_true.mp reliefcacheslots384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s408 : a<408
            ·
              exact List.all_eq_true.mp reliefcacheslots400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s432 : a<432
          ·
            by_cases s424 : a<424
            ·
              exact List.all_eq_true.mp reliefcacheslots416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots424 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s440 : a<440
            ·
              exact List.all_eq_true.mp reliefcacheslots432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s480 : a<480
        ·
          by_cases s464 : a<464
          ·
            by_cases s456 : a<456
            ·
              exact List.all_eq_true.mp reliefcacheslots448 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s472 : a<472
            ·
              exact List.all_eq_true.mp reliefcacheslots464 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots472 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s496 : a<496
          ·
            by_cases s488 : a<488
            ·
              exact List.all_eq_true.mp reliefcacheslots480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots488 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s504 : a<504
            ·
              exact List.all_eq_true.mp reliefcacheslots496 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcacheslots504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
