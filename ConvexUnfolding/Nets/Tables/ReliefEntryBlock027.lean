module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryShared

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact contact checks for representatives 1728 through 1791
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
open ConvexUnfolding.SectionK.WindingGap EntryTable EntryShared

private def g0 : List (RowSpec × Method) := [
  (⟨833,32,19,5,4,5⟩,.distance 6 14941961681561087550726990562880862470443105880120225990230074904905091622868072199634320623656086134872677300709340151227613390),
  (⟨833,33,19,5,4,5⟩,.distance 6 14941961681561087550726990562880862470443105880120225990230074904905091622868072199634320623656086134872677300709340151227613390),
  (⟨793,20,31,5,4,5⟩,.modular [(3,120611359606782243968293)]),
  (⟨793,21,31,5,4,5⟩,.modular [(3,120611359606782243968293)]),
  (⟨793,32,19,5,4,5⟩,.modular [(4,32850011246854202732752390)]),
  (⟨793,33,19,5,4,5⟩,.modular [(3,120611359606782243968293)]),
  (⟨794,20,31,5,4,5⟩,.modular [(3,76711364012764128925786)]),
  (⟨794,21,31,5,4,5⟩,.modular [(4,8312556395720552078888034)]),
  (⟨794,32,19,5,4,5⟩,.modular [(4,8312556395720552078888034)]),
  (⟨794,33,19,5,4,5⟩,.modular [(3,76711364012764128925786)]),
  (⟨795,20,31,5,4,5⟩,.modular [(3,38931240179465698679966)]),
  (⟨795,21,31,5,4,5⟩,.modular [(4,15737601483426250755254904)]),
  (⟨795,32,19,5,4,5⟩,.modular [(4,15737601483426250755254904)]),
  (⟨795,33,19,5,4,5⟩,.modular [(3,38931240179465698679966)])]
private def g1 : List (RowSpec × Method) := [
  (⟨796,20,31,5,4,5⟩,.modular [(3,149834498475200619371358)]),
  (⟨796,21,31,5,4,5⟩,.modular [(4,12182522133457005545711249)]),
  (⟨796,32,19,5,4,5⟩,.modular [(4,12182522133457005545711249)]),
  (⟨796,33,19,5,4,5⟩,.modular [(3,149834498475200619371358)]),
  (⟨797,20,31,5,4,5⟩,.modular [(3,75507380611440378322657)]),
  (⟨797,21,31,5,4,5⟩,.modular [(4,11545730718953322117708809)]),
  (⟨797,32,19,5,4,5⟩,.modular [(4,11545730718953322117708809)]),
  (⟨797,33,19,5,4,5⟩,.modular [(3,75507380611440378322657)]),
  (⟨798,20,31,5,4,5⟩,.modular [(3,19058057010738276722596)]),
  (⟨798,21,31,5,4,5⟩,.modular [(4,19653646315687635883691549)]),
  (⟨798,32,19,5,4,5⟩,.modular [(4,19653646315687635883691549)]),
  (⟨798,33,19,5,4,5⟩,.modular [(3,19058057010738276722596)])]
private def rows : List (RowSpec × Method) := g0++(g1)

set_option maxRecDepth 16000 in
private theorem keys : keysOK 1728 64 15625789379973172315530633473145583083446612456266320825941273838246512363119136189401890806326970501748075171938368 rows=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p0 : rowsOK g0=true := by decide +kernel
set_option maxRecDepth 16000 in
private theorem p1 : rowsOK g1=true := by decide +kernel
private theorem paid : rowsOK rows=true :=
  (rowsOK_append _ _ p0 p1)

theorem part027 (i : Nat) (lo : 1728≤i) (hi : i<1792) : CachedGap i :=
  block_sound 1728 64 15625789379973172315530633473145583083446612456266320825941273838246512363119136189401890806326970501748075171938368 rows keys paid i lo hi

end ConvexUnfolding.SectionK.ReliefPackets.Winding.EntryBlocks
