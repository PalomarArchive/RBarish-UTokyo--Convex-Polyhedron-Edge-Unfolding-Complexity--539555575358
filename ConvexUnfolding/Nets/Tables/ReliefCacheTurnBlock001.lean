module
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalShapes
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheturn128 : (List.range' 128 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 128 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn136 : (List.range' 136 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 136 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn144 : (List.range' 144 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 144 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn152 : (List.range' 152 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 152 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn160 : (List.range' 160 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 160 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn168 : (List.range' 168 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 168 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn176 : (List.range' 176 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 176 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn184 : (List.range' 184 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 184 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn192 : (List.range' 192 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 192 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn200 : (List.range' 200 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 200 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn208 : (List.range' 208 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 208 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn216 : (List.range' 216 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 216 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn224 : (List.range' 224 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 224 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn232 : (List.range' 232 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 232 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn240 : (List.range' 240 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 240 8 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn248 : (List.range' 248 8).all RecordCache.checkTurn=true := RecordCache.physical_turn_range 248 8 (by decide +kernel)
theorem checkRegionReliefCacheTurn1 (a : Nat) (lo : 128≤a) (hi : a<256) : RecordCache.checkTurn a=true := by
  by_cases s192 : a<192
  ·
    by_cases s160 : a<160
    ·
      by_cases s144 : a<144
      ·
        by_cases s136 : a<136
        ·
          exact List.all_eq_true.mp reliefcacheturn128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn136 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s152 : a<152
        ·
          exact List.all_eq_true.mp reliefcacheturn144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn152 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s176 : a<176
      ·
        by_cases s168 : a<168
        ·
          exact List.all_eq_true.mp reliefcacheturn160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s184 : a<184
        ·
          exact List.all_eq_true.mp reliefcacheturn176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn184 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s224 : a<224
    ·
      by_cases s208 : a<208
      ·
        by_cases s200 : a<200
        ·
          exact List.all_eq_true.mp reliefcacheturn192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s216 : a<216
        ·
          exact List.all_eq_true.mp reliefcacheturn208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s240 : a<240
      ·
        by_cases s232 : a<232
        ·
          exact List.all_eq_true.mp reliefcacheturn224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn232 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s248 : a<248
        ·
          exact List.all_eq_true.mp reliefcacheturn240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn248 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
