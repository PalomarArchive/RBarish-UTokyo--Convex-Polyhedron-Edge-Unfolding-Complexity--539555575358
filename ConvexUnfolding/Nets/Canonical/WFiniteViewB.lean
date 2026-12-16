module

public import ConvexUnfolding.Nets.Canonical.WFiniteViewProof
public import ConvexUnfolding.Nets.Canonical.WProfileB
public import ConvexUnfolding.Nets.Canonical.WCoreBCoverage
public import ConvexUnfolding.Nets.Canonical.WSweepB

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

def wContactTablesB (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) :
    WContactTables (wLayoutB H x src hx o hr) where
  reps := wGlueB
  core := coreB
  code := lk 0 wCoreBData
  rows := wCoreRowB
  pairs := 363
  count := 393
  virtuals := 0
  size := by change 49≤2048; decide
  classes := w_classes_b
  coords := w_coordinate_b
  sweep := w_explicit_b
  profile := w_profile_b
  row := w_profile_row_b H x src hx o hr
  virtual := fun _ hi => False.elim (Nat.not_lt_zero _ hi)


end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.wContactTablesB
