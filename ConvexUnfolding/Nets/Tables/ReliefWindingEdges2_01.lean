module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check2_288 : (List.range' 288 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_304 : (List.range' 304 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_320 : (List.range' 320 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_336 : (List.range' 336 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_352 : (List.range' 352 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_368 : (List.range' 368 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_384 : (List.range' 384 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_400 : (List.range' 400 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_416 : (List.range' 416 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_432 : (List.range' 432 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_448 : (List.range' 448 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_464 : (List.range' 464 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_480 : (List.range' 480 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_496 : (List.range' 496 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_512 : (List.range' 512 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_528 : (List.range' 528 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_544 : (List.range' 544 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check2_560 : (List.range' 560 16).all (fun x => HingeIntegral.integerEdge x 2)=true := by decide +kernel
theorem edgeRegion2_288 (x : Nat) (lo : 288≤x) (hi : x<576) : placedEdge x 2=true := by
  apply HingeIntegral.edge_sound x 2 (by omega)
  by_cases h288 : x<304
  · exact List.all_eq_true.mp check2_288 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h304 : x<320
  · exact List.all_eq_true.mp check2_304 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h320 : x<336
  · exact List.all_eq_true.mp check2_320 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h336 : x<352
  · exact List.all_eq_true.mp check2_336 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h352 : x<368
  · exact List.all_eq_true.mp check2_352 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h368 : x<384
  · exact List.all_eq_true.mp check2_368 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h384 : x<400
  · exact List.all_eq_true.mp check2_384 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h400 : x<416
  · exact List.all_eq_true.mp check2_400 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h416 : x<432
  · exact List.all_eq_true.mp check2_416 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h432 : x<448
  · exact List.all_eq_true.mp check2_432 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h448 : x<464
  · exact List.all_eq_true.mp check2_448 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h464 : x<480
  · exact List.all_eq_true.mp check2_464 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h480 : x<496
  · exact List.all_eq_true.mp check2_480 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h496 : x<512
  · exact List.all_eq_true.mp check2_496 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h512 : x<528
  · exact List.all_eq_true.mp check2_512 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h528 : x<544
  · exact List.all_eq_true.mp check2_528 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h544 : x<560
  · exact List.all_eq_true.mp check2_544 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check2_560 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
