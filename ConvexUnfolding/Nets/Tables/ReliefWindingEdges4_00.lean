module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check4_0 : (List.range' 0 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_16 : (List.range' 16 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_32 : (List.range' 32 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_48 : (List.range' 48 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_64 : (List.range' 64 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_80 : (List.range' 80 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_96 : (List.range' 96 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_112 : (List.range' 112 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_128 : (List.range' 128 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_144 : (List.range' 144 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_160 : (List.range' 160 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_176 : (List.range' 176 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_192 : (List.range' 192 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_208 : (List.range' 208 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_224 : (List.range' 224 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_240 : (List.range' 240 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_256 : (List.range' 256 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check4_272 : (List.range' 272 16).all (fun x => HingeIntegral.integerEdge x 4)=true := by decide +kernel
theorem edgeRegion4_0 (x : Nat) (lo : 0≤x) (hi : x<288) : placedEdge x 4=true := by
  apply HingeIntegral.edge_sound x 4 (by omega)
  by_cases h0 : x<16
  · exact List.all_eq_true.mp check4_0 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h16 : x<32
  · exact List.all_eq_true.mp check4_16 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h32 : x<48
  · exact List.all_eq_true.mp check4_32 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h48 : x<64
  · exact List.all_eq_true.mp check4_48 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h64 : x<80
  · exact List.all_eq_true.mp check4_64 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h80 : x<96
  · exact List.all_eq_true.mp check4_80 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h96 : x<112
  · exact List.all_eq_true.mp check4_96 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h112 : x<128
  · exact List.all_eq_true.mp check4_112 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h128 : x<144
  · exact List.all_eq_true.mp check4_128 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h144 : x<160
  · exact List.all_eq_true.mp check4_144 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h160 : x<176
  · exact List.all_eq_true.mp check4_160 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h176 : x<192
  · exact List.all_eq_true.mp check4_176 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h192 : x<208
  · exact List.all_eq_true.mp check4_192 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h208 : x<224
  · exact List.all_eq_true.mp check4_208 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h224 : x<240
  · exact List.all_eq_true.mp check4_224 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h240 : x<256
  · exact List.all_eq_true.mp check4_240 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h256 : x<272
  · exact List.all_eq_true.mp check4_256 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check4_272 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
