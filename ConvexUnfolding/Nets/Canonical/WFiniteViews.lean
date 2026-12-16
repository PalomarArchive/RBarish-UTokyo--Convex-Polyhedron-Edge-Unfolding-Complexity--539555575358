module

public import ConvexUnfolding.Nets.Canonical.WFiniteViewB
public import ConvexUnfolding.Nets.Canonical.WProfileMargins
public import ConvexUnfolding.Nets.Canonical.WCoreACoverage
public import ConvexUnfolding.Nets.Canonical.WSweepAxes

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The two certified finite components of the canonical view

The A table covers the entire A view. The B table covers its 49 template
faces. Its additional terminal source triangle is addressed separately.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionI.PropW.IdentCheck ConvexUnfolding.SectionI.PropW.IdentCore
open ConvexUnfolding.SectionI.PropW.BindData ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

def wContactTablesA (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) :
    WContactTables (wLayoutA H x src hx o hr) where
  reps := wGlueA
  core := coreA
  code := lk 0 wCoreAData
  rows := wCoreRowA
  pairs := 21839
  count := 25585
  virtuals := 3
  size := by change 1750≤2048; decide
  classes := w_classes_a
  coords := w_coordinate_a
  sweep := w_explicit_a
  profile := w_profile_a
  row := w_profile_row_a H x src hx o hr
  virtual := fun i hi => ⟨rfl,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,w_profile_virtual H x src hx o hr i hi⟩


end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.wContactTablesA
#print axioms ConvexUnfolding.SectionJ.Canonical.wContactTablesB
#print axioms ConvexUnfolding.SectionJ.Canonical.w_finite_views
