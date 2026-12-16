module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge19980 : (List.range' 19980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20000 : (List.range' 20000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20020 : (List.range' 20020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20040 : (List.range' 20040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20060 : (List.range' 20060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20080 : (List.range' 20080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20100 : (List.range' 20100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20120 : (List.range' 20120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20140 : (List.range' 20140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20160 : (List.range' 20160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20180 : (List.range' 20180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20200 : (List.range' 20200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20220 : (List.range' 20220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20240 : (List.range' 20240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20260 : (List.range' 20260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20280 : (List.range' 20280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20300 : (List.range' 20300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20320 : (List.range' 20320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20340 : (List.range' 20340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20360 : (List.range' 20360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20380 : (List.range' 20380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20400 : (List.range' 20400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20420 : (List.range' 20420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20440 : (List.range' 20440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20460 : (List.range' 20460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20480 : (List.range' 20480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge20500 : (List.range' 20500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge37 (a : Nat) (lo : 19980≤a) (hi : a<20520) : numericAngleCheck a=true := by
  by_cases s20240 : a<20240
  ·
    by_cases s20100 : a<20100
    ·
      by_cases s20040 : a<20040
      ·
        by_cases s20000 : a<20000
        ·
          exact List.all_eq_true.mp reliefangleedge19980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20020 : a<20020
          ·
            exact List.all_eq_true.mp reliefangleedge20000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20060 : a<20060
        ·
          exact List.all_eq_true.mp reliefangleedge20040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20080 : a<20080
          ·
            exact List.all_eq_true.mp reliefangleedge20060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20160 : a<20160
      ·
        by_cases s20120 : a<20120
        ·
          exact List.all_eq_true.mp reliefangleedge20100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20140 : a<20140
          ·
            exact List.all_eq_true.mp reliefangleedge20120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20200 : a<20200
        ·
          by_cases s20180 : a<20180
          ·
            exact List.all_eq_true.mp reliefangleedge20160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20220 : a<20220
          ·
            exact List.all_eq_true.mp reliefangleedge20200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s20380 : a<20380
    ·
      by_cases s20300 : a<20300
      ·
        by_cases s20260 : a<20260
        ·
          exact List.all_eq_true.mp reliefangleedge20240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20280 : a<20280
          ·
            exact List.all_eq_true.mp reliefangleedge20260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20340 : a<20340
        ·
          by_cases s20320 : a<20320
          ·
            exact List.all_eq_true.mp reliefangleedge20300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20360 : a<20360
          ·
            exact List.all_eq_true.mp reliefangleedge20340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20440 : a<20440
      ·
        by_cases s20400 : a<20400
        ·
          exact List.all_eq_true.mp reliefangleedge20380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20420 : a<20420
          ·
            exact List.all_eq_true.mp reliefangleedge20400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20480 : a<20480
        ·
          by_cases s20460 : a<20460
          ·
            exact List.all_eq_true.mp reliefangleedge20440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s20500 : a<20500
          ·
            exact List.all_eq_true.mp reliefangleedge20480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge20500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
