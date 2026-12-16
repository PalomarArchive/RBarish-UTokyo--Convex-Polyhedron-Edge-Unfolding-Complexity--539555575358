module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix01
public import ConvexUnfolding.Nets.Tables.ReliefEntryMatrix07

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 11264 through 11327
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨628,26,37,6,4,5⟩,.lattice Bases.axes126 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨628,27,37,6,4,5⟩,.lattice Bases.axes126 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨628,26,34,6,4,5⟩,.lattice Bases.axes126 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨628,27,34,6,4,5⟩,.lattice Bases.axes126 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨628,38,25,6,4,5⟩,.lattice Bases.axes126 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨628,39,25,6,4,5⟩,.lattice Bases.axes126 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨628,35,25,6,4,5⟩,.lattice Bases.axes126 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨628,36,25,6,4,5⟩,.lattice Bases.axes126 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def g1 : List (RowSpec × Method) := [
  (⟨628,26,37,6,4,4⟩,.distance 6 258843013976701686002825658117856996667248421956343262505317250592980766433058730442686534063228584309282),
  (⟨628,27,37,6,4,4⟩,.modular [(8,869560937057742194),(5,149753915029238210262),(6,1040635042158338635),(7,45)]),
  (⟨628,26,473,6,4,4⟩,.distance 6 258843013976701686002825658117856996667248421956343262505317250592980766433058730442686534063228584309282),
  (⟨628,27,473,6,4,4⟩,.modular [(8,869560937057742194),(5,149753915029238210262),(6,1040635042158338635),(7,45)]),
  (⟨628,26,25,6,4,4⟩,.distance 6 258843013976701686002825658117856996667248421956343262505317250592980766433058730442686534063228584309282),
  (⟨628,27,25,6,4,4⟩,.modular [(8,869560937057742194),(5,149753915029238210262),(6,1040635042158338635),(7,45)]),
  (⟨628,38,25,6,4,4⟩,.distance 6 258843013976701686002825658117856996667248421956343262505317250592980766433058730442686534063228584309282),
  (⟨628,39,25,6,4,4⟩,.modular [(8,869560937057742194),(5,149753915029238210262),(6,1040635042158338635),(7,45)]),
  (⟨628,474,25,6,4,4⟩,.distance 6 258843013976701686002825658117856996667248421956343262505317250592980766433058730442686534063228584309282),
  (⟨628,475,25,6,4,4⟩,.modular [(8,869560937057742194),(5,149753915029238210262),(6,1040635042158338635),(7,45)])]
private def g2 : List (RowSpec × Method) := [
  (⟨629,26,34,6,4,5⟩,.lattice Bases.axes18 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨629,27,34,6,4,5⟩,.lattice Bases.axes18 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨629,26,37,6,4,5⟩,.lattice Bases.axes18 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨629,27,37,6,4,5⟩,.lattice Bases.axes18 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨629,35,25,6,4,5⟩,.lattice Bases.axes18 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨629,36,25,6,4,5⟩,.lattice Bases.axes18 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨629,38,25,6,4,5⟩,.lattice Bases.axes18 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨629,39,25,6,4,5⟩,.lattice Bases.axes18 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def g3 : List (RowSpec × Method) := [
  (⟨630,26,37,6,4,5⟩,.lattice Bases.axes112 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨630,27,37,6,4,5⟩,.lattice Bases.axes112 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨630,26,34,6,4,5⟩,.lattice Bases.axes112 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨630,27,34,6,4,5⟩,.lattice Bases.axes112 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨630,38,25,6,4,5⟩,.lattice Bases.axes112 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨630,39,25,6,4,5⟩,.lattice Bases.axes112 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨630,35,25,6,4,5⟩,.lattice Bases.axes112 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6),
  (⟨630,36,25,6,4,5⟩,.lattice Bases.axes112 [3,0,1,2,4,5,6,7,8,9,10,11,12] 6)]
private def g4 : List (RowSpec × Method) := [
  (⟨630,26,37,6,4,4⟩,.distance 6 42382724304135225906080360124361326047027225101009346421248767416981570143322383570130275491990204021677),
  (⟨630,27,37,6,4,4⟩,.modular [(3,1087295427642229613),(5,164360537985195072865),(7,1910997519135045237)]),
  (⟨630,26,473,6,4,4⟩,.distance 6 42382724304135225906080360124361326047027225101009346421248767416981570143322383570130275491990204021677),
  (⟨630,27,473,6,4,4⟩,.modular [(3,1087295427642229613),(5,164360537985195072865),(7,1910997519135045237)]),
  (⟨630,26,25,6,4,4⟩,.distance 6 42382724304135225906080360124361326047027225101009346421248767416981570143322383570130275491990204021677),
  (⟨630,27,25,6,4,4⟩,.modular [(3,1087295427642229613),(5,164360537985195072865),(7,1910997519135045237)])]
private def rows : List (RowSpec × Method) := g0++(g1++(g2++(g3++(g4))))

set_option maxRecDepth 16000 in
private theorem keys : keysOK 11264 64 20629219036473116693633752466357719105170013584929638013549311819151416531659439312963583549729725985439782630334528 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p2 : rowsOK g2=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p3 : rowsOK g3=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p4 : rowsOK g4=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 (rowsOK_append _ _ p1 (rowsOK_append _ _ p2 (rowsOK_append _ _ p3 p4))))

theorem part176 (i : Nat) (lo : 11264≤i) (hi : i<11328) : CachedGap i :=
  block_sound 11264 64 20629219036473116693633752466357719105170013584929638013549311819151416531659439312963583549729725985439782630334528 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
