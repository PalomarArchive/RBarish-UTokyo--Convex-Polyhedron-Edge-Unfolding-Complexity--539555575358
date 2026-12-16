module

public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0_00
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0_01
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0_02
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0_03
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0_04
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0_05
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0_06
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0_07
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0_08
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges0_09

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All edge checks on exterior placement 0
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

theorem edgeCheck_sheet_0 (z : Nat) (hhi : z<2697) : edgeCheck 0 z=true := by
  by_cases h0 : z<155
  · exact edgeCheck_block_0_0 z (by omega) h0
  by_cases h1 : z<228
  · exact edgeCheck_block_0_1 z (by omega) h1
  by_cases h2 : z<272
  · exact edgeCheck_block_0_2 z (by omega) h2
  by_cases h3 : z<339
  · exact edgeCheck_block_0_3 z (by omega) h3
  by_cases h4 : z<361
  · exact edgeCheck_block_0_4 z (by omega) h4
  by_cases h5 : z<1079
  · exact edgeCheck_block_0_5 z (by omega) h5
  by_cases h6 : z<1127
  · exact edgeCheck_block_0_6 z (by omega) h6
  by_cases h7 : z<1172
  · exact edgeCheck_block_0_7 z (by omega) h7
  by_cases h8 : z<2073
  · exact edgeCheck_block_0_8 z (by omega) h8
  exact edgeCheck_block_0_9 z (by omega) hhi

#print axioms edgeCheck_sheet_0
end ConvexUnfolding.SectionK.ExteriorAtlas
