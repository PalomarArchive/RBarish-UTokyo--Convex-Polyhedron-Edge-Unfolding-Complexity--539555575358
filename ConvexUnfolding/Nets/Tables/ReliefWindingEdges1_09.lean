module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check1_2592 : (List.range' 2592 16).all (fun x => HingeIntegral.integerEdge x 1)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check1_2608 : (List.range' 2608 16).all (fun x => HingeIntegral.integerEdge x 1)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check1_2624 : (List.range' 2624 16).all (fun x => HingeIntegral.integerEdge x 1)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check1_2640 : (List.range' 2640 16).all (fun x => HingeIntegral.integerEdge x 1)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check1_2656 : (List.range' 2656 16).all (fun x => HingeIntegral.integerEdge x 1)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check1_2672 : (List.range' 2672 16).all (fun x => HingeIntegral.integerEdge x 1)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check1_2688 : (List.range' 2688 9).all (fun x => HingeIntegral.integerEdge x 1)=true := by decide +kernel
theorem edgeRegion1_2592 (x : Nat) (lo : 2592≤x) (hi : x<2697) : placedEdge x 1=true := by
  apply HingeIntegral.edge_sound x 1 (by omega)
  by_cases h2592 : x<2608
  · exact List.all_eq_true.mp check1_2592 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2608 : x<2624
  · exact List.all_eq_true.mp check1_2608 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2624 : x<2640
  · exact List.all_eq_true.mp check1_2624 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2640 : x<2656
  · exact List.all_eq_true.mp check1_2640 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2656 : x<2672
  · exact List.all_eq_true.mp check1_2656 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2672 : x<2688
  · exact List.all_eq_true.mp check1_2672 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check1_2688 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
