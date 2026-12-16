module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots00
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots01
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots02
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots03
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots04
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots05
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots06
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots07
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots08
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots09
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots10
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots11
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSlots12

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Complete slots check

-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

theorem slotCheck_all (i : Nat) (hi : i<6307) : slotCheck i=true := by
  by_cases h0 : i<512
  · exact slotCheck_from_0 i (by omega) h0
  by_cases h1 : i<1024
  · exact slotCheck_from_512 i (by omega) h1
  by_cases h2 : i<1536
  · exact slotCheck_from_1024 i (by omega) h2
  by_cases h3 : i<2048
  · exact slotCheck_from_1536 i (by omega) h3
  by_cases h4 : i<2560
  · exact slotCheck_from_2048 i (by omega) h4
  by_cases h5 : i<3072
  · exact slotCheck_from_2560 i (by omega) h5
  by_cases h6 : i<3584
  · exact slotCheck_from_3072 i (by omega) h6
  by_cases h7 : i<4096
  · exact slotCheck_from_3584 i (by omega) h7
  by_cases h8 : i<4608
  · exact slotCheck_from_4096 i (by omega) h8
  by_cases h9 : i<5120
  · exact slotCheck_from_4608 i (by omega) h9
  by_cases h10 : i<5632
  · exact slotCheck_from_5120 i (by omega) h10
  by_cases h11 : i<6144
  · exact slotCheck_from_5632 i (by omega) h11
  exact slotCheck_from_6144 i (by omega) hi

#print axioms slotCheck_all
end ConvexUnfolding.SectionK.ExteriorAtlas
