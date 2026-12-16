module
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared
public import ConvexUnfolding.Nets.Tables.ReliefEntryTable

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 768 through 831
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨766,20,31,5,4,5⟩,.modular [(3,171686471003601757326113)]),
  (⟨766,21,31,5,4,5⟩,.modular [(4,17147995070476072799620095)]),
  (⟨766,32,19,5,4,5⟩,.modular [(4,17147995070476072799620095)]),
  (⟨766,33,19,5,4,5⟩,.modular [(3,171686471003601757326113)]),
  (⟨767,20,31,5,4,5⟩,.modular [(3,42796731597830499749910)]),
  (⟨767,21,31,5,4,5⟩,.modular [(4,3618054731434115773552119)]),
  (⟨767,32,19,5,4,5⟩,.modular [(4,3618054731434115773552119)]),
  (⟨767,33,19,5,4,5⟩,.modular [(3,42796731597830499749910)]),
  (⟨555,20,31,5,4,5⟩,.modular [(3,76449822949122479507818)]),
  (⟨555,21,31,5,4,5⟩,.modular [(4,1568046500712757782079374)]),
  (⟨555,32,19,5,4,5⟩,.modular [(4,1568046500712757782079374)]),
  (⟨555,33,19,5,4,5⟩,.modular [(3,76449822949122479507818)])]
private def g1 : List (RowSpec × Method) := [
  (⟨556,20,31,5,4,5⟩,.modular [(8,7491843682801240260001)]),
  (⟨556,21,31,5,4,5⟩,.modular [(6,23280543512691508906232251)]),
  (⟨556,32,19,5,4,5⟩,.modular [(6,23280543512691508906232251)]),
  (⟨556,33,19,5,4,5⟩,.modular [(8,7491843682801240260001)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 768 64 9371808067225451221674896306867692615139548131326755165901354606082798564958675447464584571753073137313269154586688 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part012 (i : Nat) (lo : 768≤i) (hi : i<832) : CachedGap i :=
  block_sound 768 64 9371808067225451221674896306867692615139548131326755165901354606082798564958675447464584571753073137313269154586688 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
