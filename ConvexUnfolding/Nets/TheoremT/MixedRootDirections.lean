module
public import ConvexUnfolding.Nets.TheoremT.MixedAxisAlgebra
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeRows
public import ConvexUnfolding.Nets.TheoremT.ConBody

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The two interior root face lists and affine corner weights carrying a
chosen direction. The physical baseline uses these weights in its own
corner order.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionC.SourcePlacement ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionK.SourceSpokes ConvexUnfolding.SectionK.ExteriorAtlas
open ConvexUnfolding.SectionK.ExteriorGrid

def interiorRootFaces (r : Nat) : List Nat :=
  if r=0 then [0,1,2,3,4,5,6,7,137,139,140,286]
  else [140,141,143,144,145,146,147,148,149,150,151,281]

def dirWeights (a b c e : Rat × Rat) : Rat × Rat × Rat :=
  let v := det e (sub c a)/8
  let w := det (sub b a) e/8
  (1-v-w,v,w)

theorem direction_carried (a b c e : Rat × Rat) :
    sub (carry (⟨a,b,c⟩ : Triangle Rat) (dirWeights a b c e)) a=
      (orient a b c/8*e.1,orient a b c/8*e.2) := by
  apply Prod.ext <;> simp only [dirWeights,carry,combination,det,sub,orient] <;> grind

#print axioms direction_carried
end ConvexUnfolding.SectionK.MixedFaces
