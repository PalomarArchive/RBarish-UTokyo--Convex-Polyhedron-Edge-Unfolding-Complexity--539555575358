module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPoints00
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPoints01
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPoints02
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPoints03
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPoints04
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPoints05
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPoints06
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPoints07

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Complete points check

-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

theorem pointCheck_all (i : Nat) (hi : i<4004) : pointCheck i=true := by
  by_cases h0 : i<512
  · exact pointCheck_from_0 i (by omega) h0
  by_cases h1 : i<1024
  · exact pointCheck_from_512 i (by omega) h1
  by_cases h2 : i<1536
  · exact pointCheck_from_1024 i (by omega) h2
  by_cases h3 : i<2048
  · exact pointCheck_from_1536 i (by omega) h3
  by_cases h4 : i<2560
  · exact pointCheck_from_2048 i (by omega) h4
  by_cases h5 : i<3072
  · exact pointCheck_from_2560 i (by omega) h5
  by_cases h6 : i<3584
  · exact pointCheck_from_3072 i (by omega) h6
  exact pointCheck_from_3584 i (by omega) hi

#print axioms pointCheck_all
end ConvexUnfolding.SectionK.ExteriorAtlas
