module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasIncidence
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasEdges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# No decoded exterior vertex lies properly inside a nondegenerate exterior edge
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.TheoremT
theorem exterior_no_open_edge (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (f g : Nat) (hf : f<1797) (hg : g<1797)
    (k l p : Fin 3) (hne : tableCorner P N e f k≠tableCorner P N e f l)
    (t : Rat) (ht : 0<t) (ht' : t<1) :
    tableCorner P N e g p≠betweenPt (tableCorner P N e f k) (tableCorner P N e f l) t :=
  actual_open_segment P N e hP hd f g hf hg k l p hne edgeCheck_all t ht ht'

#print axioms exterior_no_open_edge
end ConvexUnfolding.SectionK.ExteriorAtlas
