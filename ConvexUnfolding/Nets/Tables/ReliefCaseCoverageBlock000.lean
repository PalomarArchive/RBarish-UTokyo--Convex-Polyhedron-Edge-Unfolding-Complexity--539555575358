module
public import ConvexUnfolding.Nets.Tables.ReliefLookupPair
public import ConvexUnfolding.Nets.Tables.ReliefContactCoverageCheck
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcasecoverage0 : (List.range' 0 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage12 : (List.range' 12 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage24 : (List.range' 24 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage36 : (List.range' 36 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage48 : (List.range' 48 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage60 : (List.range' 60 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage72 : (List.range' 72 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage84 : (List.range' 84 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage96 : (List.range' 96 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage108 : (List.range' 108 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage120 : (List.range' 120 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage132 : (List.range' 132 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage144 : (List.range' 144 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage156 : (List.range' 156 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage168 : (List.range' 168 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage180 : (List.range' 180 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage192 : (List.range' 192 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage204 : (List.range' 204 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage216 : (List.range' 216 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage228 : (List.range' 228 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage240 : (List.range' 240 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage252 : (List.range' 252 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage264 : (List.range' 264 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage276 : (List.range' 276 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage288 : (List.range' 288 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage300 : (List.range' 300 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage312 : (List.range' 312 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage324 : (List.range' 324 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage336 : (List.range' 336 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage348 : (List.range' 348 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage360 : (List.range' 360 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage372 : (List.range' 372 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage384 : (List.range' 384 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage396 : (List.range' 396 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage408 : (List.range' 408 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage420 : (List.range' 420 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage432 : (List.range' 432 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage444 : (List.range' 444 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage456 : (List.range' 456 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage468 : (List.range' 468 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage480 : (List.range' 480 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage492 : (List.range' 492 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage504 : (List.range' 504 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage516 : (List.range' 516 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcasecoverage528 : (List.range' 528 12).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
theorem checkRegionReliefCaseCoverage0 (a : Nat) (lo : 0≤a) (hi : a<540) : checkCoverage a=true := by
  by_cases s264 : a<264
  ·
    by_cases s132 : a<132
    ·
      by_cases s60 : a<60
      ·
        by_cases s24 : a<24
        ·
          by_cases s12 : a<12
          ·
            exact List.all_eq_true.mp reliefcasecoverage0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefcasecoverage12 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36 : a<36
          ·
            exact List.all_eq_true.mp reliefcasecoverage24 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s48 : a<48
            ·
              exact List.all_eq_true.mp reliefcasecoverage36 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage48 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s96 : a<96
        ·
          by_cases s72 : a<72
          ·
            exact List.all_eq_true.mp reliefcasecoverage60 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s84 : a<84
            ·
              exact List.all_eq_true.mp reliefcasecoverage72 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage84 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s108 : a<108
          ·
            exact List.all_eq_true.mp reliefcasecoverage96 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s120 : a<120
            ·
              exact List.all_eq_true.mp reliefcasecoverage108 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s192 : a<192
      ·
        by_cases s156 : a<156
        ·
          by_cases s144 : a<144
          ·
            exact List.all_eq_true.mp reliefcasecoverage132 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefcasecoverage144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s168 : a<168
          ·
            exact List.all_eq_true.mp reliefcasecoverage156 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s180 : a<180
            ·
              exact List.all_eq_true.mp reliefcasecoverage168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s228 : a<228
        ·
          by_cases s204 : a<204
          ·
            exact List.all_eq_true.mp reliefcasecoverage192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s216 : a<216
            ·
              exact List.all_eq_true.mp reliefcasecoverage204 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s240 : a<240
          ·
            exact List.all_eq_true.mp reliefcasecoverage228 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s252 : a<252
            ·
              exact List.all_eq_true.mp reliefcasecoverage240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage252 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s396 : a<396
    ·
      by_cases s324 : a<324
      ·
        by_cases s288 : a<288
        ·
          by_cases s276 : a<276
          ·
            exact List.all_eq_true.mp reliefcasecoverage264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefcasecoverage276 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s300 : a<300
          ·
            exact List.all_eq_true.mp reliefcasecoverage288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s312 : a<312
            ·
              exact List.all_eq_true.mp reliefcasecoverage300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s360 : a<360
        ·
          by_cases s336 : a<336
          ·
            exact List.all_eq_true.mp reliefcasecoverage324 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s348 : a<348
            ·
              exact List.all_eq_true.mp reliefcasecoverage336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage348 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s372 : a<372
          ·
            exact List.all_eq_true.mp reliefcasecoverage360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s384 : a<384
            ·
              exact List.all_eq_true.mp reliefcasecoverage372 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s468 : a<468
      ·
        by_cases s432 : a<432
        ·
          by_cases s408 : a<408
          ·
            exact List.all_eq_true.mp reliefcasecoverage396 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s420 : a<420
            ·
              exact List.all_eq_true.mp reliefcasecoverage408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s444 : a<444
          ·
            exact List.all_eq_true.mp reliefcasecoverage432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s456 : a<456
            ·
              exact List.all_eq_true.mp reliefcasecoverage444 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s504 : a<504
        ·
          by_cases s480 : a<480
          ·
            exact List.all_eq_true.mp reliefcasecoverage468 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s492 : a<492
            ·
              exact List.all_eq_true.mp reliefcasecoverage480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage492 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s516 : a<516
          ·
            exact List.all_eq_true.mp reliefcasecoverage504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            by_cases s528 : a<528
            ·
              exact List.all_eq_true.mp reliefcasecoverage516 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
            ·
              exact List.all_eq_true.mp reliefcasecoverage528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
