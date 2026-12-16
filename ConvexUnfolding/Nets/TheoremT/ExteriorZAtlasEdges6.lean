module

public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges6_00
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges6_01
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges6_02
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges6_03
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges6_04
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges6_05
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges6_06

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All edge checks on exterior placement 6
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

theorem edgeCheck_sheet_6 (z : Nat) (hhi : z<2697) : edgeCheck 6 z=true := by
  by_cases h0 : z<49
  · exact edgeCheck_block_6_0 z (by omega) h0
  by_cases h1 : z<121
  · exact edgeCheck_block_6_1 z (by omega) h1
  by_cases h2 : z<308
  · exact edgeCheck_block_6_2 z (by omega) h2
  by_cases h3 : z<385
  · exact edgeCheck_block_6_3 z (by omega) h3
  by_cases h4 : z<911
  · exact edgeCheck_block_6_4 z (by omega) h4
  by_cases h5 : z<2357
  · exact edgeCheck_block_6_5 z (by omega) h5
  exact edgeCheck_block_6_6 z (by omega) hhi

#print axioms edgeCheck_sheet_6
end ConvexUnfolding.SectionK.ExteriorAtlas
