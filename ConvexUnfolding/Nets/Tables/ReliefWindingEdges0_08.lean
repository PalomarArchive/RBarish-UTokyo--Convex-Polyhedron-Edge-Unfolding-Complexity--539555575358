module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check0_2304 : (List.range' 2304 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2320 : (List.range' 2320 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2336 : (List.range' 2336 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2352 : (List.range' 2352 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2368 : (List.range' 2368 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2384 : (List.range' 2384 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2400 : (List.range' 2400 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2416 : (List.range' 2416 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2432 : (List.range' 2432 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2448 : (List.range' 2448 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2464 : (List.range' 2464 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2480 : (List.range' 2480 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2496 : (List.range' 2496 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2512 : (List.range' 2512 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2528 : (List.range' 2528 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2544 : (List.range' 2544 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2560 : (List.range' 2560 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2576 : (List.range' 2576 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
theorem edgeRegion0_2304 (x : Nat) (lo : 2304≤x) (hi : x<2592) : placedEdge x 0=true := by
  apply HingeIntegral.edge_sound x 0 (by omega)
  by_cases h2304 : x<2320
  · exact List.all_eq_true.mp check0_2304 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2320 : x<2336
  · exact List.all_eq_true.mp check0_2320 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2336 : x<2352
  · exact List.all_eq_true.mp check0_2336 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2352 : x<2368
  · exact List.all_eq_true.mp check0_2352 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2368 : x<2384
  · exact List.all_eq_true.mp check0_2368 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2384 : x<2400
  · exact List.all_eq_true.mp check0_2384 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2400 : x<2416
  · exact List.all_eq_true.mp check0_2400 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2416 : x<2432
  · exact List.all_eq_true.mp check0_2416 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2432 : x<2448
  · exact List.all_eq_true.mp check0_2432 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2448 : x<2464
  · exact List.all_eq_true.mp check0_2448 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2464 : x<2480
  · exact List.all_eq_true.mp check0_2464 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2480 : x<2496
  · exact List.all_eq_true.mp check0_2480 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2496 : x<2512
  · exact List.all_eq_true.mp check0_2496 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2512 : x<2528
  · exact List.all_eq_true.mp check0_2512 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2528 : x<2544
  · exact List.all_eq_true.mp check0_2528 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2544 : x<2560
  · exact List.all_eq_true.mp check0_2544 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2560 : x<2576
  · exact List.all_eq_true.mp check0_2560 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check0_2576 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
