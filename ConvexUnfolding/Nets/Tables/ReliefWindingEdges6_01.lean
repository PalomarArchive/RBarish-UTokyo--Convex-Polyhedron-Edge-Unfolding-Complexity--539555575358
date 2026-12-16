module
public import ConvexUnfolding.Nets.Tables.ReliefIndexedHinges
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check6_288 : (List.range' 288 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_304 : (List.range' 304 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_320 : (List.range' 320 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_336 : (List.range' 336 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_352 : (List.range' 352 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_368 : (List.range' 368 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_384 : (List.range' 384 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_400 : (List.range' 400 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_416 : (List.range' 416 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_432 : (List.range' 432 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_448 : (List.range' 448 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_464 : (List.range' 464 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_480 : (List.range' 480 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_496 : (List.range' 496 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_512 : (List.range' 512 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_528 : (List.range' 528 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_544 : (List.range' 544 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check6_560 : (List.range' 560 16).all (fun x => indexedHinge x 6)=true := by decide +kernel
theorem edgeRegion6_288 (x : Nat) (lo : 288≤x) (hi : x<576) : placedEdge x 6=true := by
  rw [←indexedHinge_eq x 6 (by omega)]
  by_cases h288 : x<304
  · exact List.all_eq_true.mp check6_288 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h304 : x<320
  · exact List.all_eq_true.mp check6_304 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h320 : x<336
  · exact List.all_eq_true.mp check6_320 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h336 : x<352
  · exact List.all_eq_true.mp check6_336 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h352 : x<368
  · exact List.all_eq_true.mp check6_352 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h368 : x<384
  · exact List.all_eq_true.mp check6_368 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h384 : x<400
  · exact List.all_eq_true.mp check6_384 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h400 : x<416
  · exact List.all_eq_true.mp check6_400 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h416 : x<432
  · exact List.all_eq_true.mp check6_416 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h432 : x<448
  · exact List.all_eq_true.mp check6_432 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h448 : x<464
  · exact List.all_eq_true.mp check6_448 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h464 : x<480
  · exact List.all_eq_true.mp check6_464 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h480 : x<496
  · exact List.all_eq_true.mp check6_480 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h496 : x<512
  · exact List.all_eq_true.mp check6_496 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h512 : x<528
  · exact List.all_eq_true.mp check6_512 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h528 : x<544
  · exact List.all_eq_true.mp check6_528 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h544 : x<560
  · exact List.all_eq_true.mp check6_544 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check6_560 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
