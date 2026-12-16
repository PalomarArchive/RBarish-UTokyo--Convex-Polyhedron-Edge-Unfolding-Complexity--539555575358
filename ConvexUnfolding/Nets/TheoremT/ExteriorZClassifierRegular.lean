module

public import ConvexUnfolding.Nets.TheoremT.ExteriorNoUnexpected
public import ConvexUnfolding.Nets.TheoremT.ExteriorZAtlasIncidence

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every pair of decoded exterior model faces has a regular classifier result
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionK.ExteriorAtlas

theorem table_list_corner (P : Nat → Q2) (N : Nat) (e : W) (f : Nat) (p : Q2)
    (hp : p∈corners3 (nominalLayout P N e f)) : ∃ k : Fin 3, tableCorner P N e f k=p := by
  simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact ⟨0,(nominal_corner_table P N e f 0).symm⟩
  · exact ⟨1,(nominal_corner_table P N e f 1).symm⟩
  · exact ⟨2,(nominal_corner_table P N e f 2).symm⟩

theorem decoded_no_proper_vertex (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (f g : Nat) (hf : f<1797) (hg : g<1797) :
    NoProperVertex (nominalLayout P N e f) (nominalLayout P N e g) := by
  rintro p hp ⟨a,ha,b,hb,hab,t,ht,ht',hpt⟩
  obtain ⟨k,rfl⟩ := table_list_corner P N e f p hp
  obtain ⟨l,rfl⟩ := table_list_corner P N e g a ha
  obtain ⟨i,rfl⟩ := table_list_corner P N e g b hb
  exact exterior_no_open_edge P N e hP hd g f hg hf l i k hab t ht ht' hpt

set_option maxHeartbeats 900000 in
theorem decoded_classifier_regular (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (f g : Nat) (hf : f<1797) (hg : g<1797) :
    classifyPair (layoutTri P N e f) (layoutTri P N e g)≠.unexpected := by
  change classifyPair (corners3 (nominalLayout P N e f)) (corners3 (nominalLayout P N e g))≠.unexpected
  exact regular_classifier (nominalLayout P N e f) (nominalLayout P N e g) (nominal_layout_positive P N e hP hd f hf) (nominal_layout_positive P N e hP hd g hg)
    (decoded_no_proper_vertex P N e hP hd f g hf hg) (decoded_no_proper_vertex P N e hP hd g f hg hf)

#print axioms decoded_classifier_regular
end ConvexUnfolding.SectionK.ExteriorSAT
