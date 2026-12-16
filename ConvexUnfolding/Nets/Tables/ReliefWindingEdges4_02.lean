module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check4_576 : (List.range' 576 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_592 : (List.range' 592 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_608 : (List.range' 608 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_624 : (List.range' 624 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_640 : (List.range' 640 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_656 : (List.range' 656 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_672 : (List.range' 672 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_688 : (List.range' 688 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_704 : (List.range' 704 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_720 : (List.range' 720 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_736 : (List.range' 736 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_752 : (List.range' 752 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_768 : (List.range' 768 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_784 : (List.range' 784 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_800 : (List.range' 800 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_816 : (List.range' 816 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_832 : (List.range' 832 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_848 : (List.range' 848 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
theorem edgeRegion4_576 (x : Nat) (lo : 576≤x) (hi : x<864) : placedEdge x 4=true := by
  apply HingeIntegral.edge_sound x 4 (by omega)
  by_cases h576 : x<592
  · exact List.all_eq_true.mp check4_576 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h592 : x<608
  · exact List.all_eq_true.mp check4_592 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h608 : x<624
  · exact List.all_eq_true.mp check4_608 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h624 : x<640
  · exact List.all_eq_true.mp check4_624 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h640 : x<656
  · exact List.all_eq_true.mp check4_640 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h656 : x<672
  · exact List.all_eq_true.mp check4_656 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h672 : x<688
  · exact List.all_eq_true.mp check4_672 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h688 : x<704
  · exact List.all_eq_true.mp check4_688 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h704 : x<720
  · exact List.all_eq_true.mp check4_704 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h720 : x<736
  · exact List.all_eq_true.mp check4_720 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h736 : x<752
  · exact List.all_eq_true.mp check4_736 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h752 : x<768
  · exact List.all_eq_true.mp check4_752 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h768 : x<784
  · exact List.all_eq_true.mp check4_768 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h784 : x<800
  · exact List.all_eq_true.mp check4_784 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h800 : x<816
  · exact List.all_eq_true.mp check4_800 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h816 : x<832
  · exact List.all_eq_true.mp check4_816 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h832 : x<848
  · exact List.all_eq_true.mp check4_832 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check4_848 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
