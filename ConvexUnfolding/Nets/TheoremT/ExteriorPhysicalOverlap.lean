module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalRows
public import ConvexUnfolding.Nets.TheoremT.ExteriorOverlapRows
public import ConvexUnfolding.Nets.TheoremT.ExteriorInteriorFail

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# U(a) rejection in the actual S6 records for a flat exterior overlap
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorOverlap

open ConvexUnfolding.RationalDevelopmentCertificate
open Lean.Grind ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib.H2W ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts ConvexUnfolding.SectionK.ExteriorGrid

noncomputable section

theorem normalized_four (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (a b c d : Q2) :
    det2 (sub2 (normalize s t a) (normalize s t b)) (sub2 (normalize s t c) (normalize s t d))=
      (orient t.a t.b t.c/orient s.a s.b s.c)*det2 (sub2 a b) (sub2 c d) := by
  rw [det_difference,det_difference,normalize_orient s t hd hg,normalize_orient s t hd hg]
  grind

theorem image_side_reserve (d : Rat) (C : Q2 → Prop) (hC : PositiveSideReserve C d)
    (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t) :
    PositiveSideReserve (fun p => ∃ z, C z ∧ normalize s t z=p) d := by
  rintro _ _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ ⟨z,hz,rfl⟩ h
  rw [normalized_four s t hd hg] at h ⊢
  rcases normalize_sign s t hd hg with e|e
  · rw [e,Rat.one_mul] at h ⊢
    exact hC a b c z ha hb hc hz h
  · rw [e] at h ⊢
    have hr : det2 (sub2 b a) (sub2 c z)= -1*det2 (sub2 a b) (sub2 c z) := by
      unfold det2 sub2; grind
    rw [←hr] at h ⊢
    exact hC b a c z hb ha hc hz h

theorem carry_corner (t : Triangle Rat) (w : Wt) (hw : w∈U3) :
    ∃ k : Fin 3, carry t w=corner t k := by
  simp only [U3,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨0,carry_e0 _⟩
  · exact ⟨1,carry_e1 _⟩
  · exact ⟨2,carry_e2 _⟩

theorem ordered_placed_shape (o : SectionD.BinarySourceAssembly.Output) (N : Nat) (e : W)
    (Lay : Nat → Triangle Rat) (fi : Nat → Nat) (ord : Nat → Order) (s t : Triangle Rat)
    (hpos : ∀ a, a<1797 → ∀ k : Fin 3, corner (Lay (fi a)) ((ord a).index k)=
      normalize s t (tableCorner (refP o) N e a k)) (a : Nat) (ha : a<1797) :
    permute (ord a) (Lay (fi a))=mapTriangle (normalize s t) (nominalLayout (refP o) N e a) := by
  have h (k : Fin 3) : corner (permute (ord a) (Lay (fi a))) k=
      corner (mapTriangle (normalize s t) (nominalLayout (refP o) N e a)) k := by
    rw [corner_permute,corner_map,nominal_corner_table]
    exact hpos a ha k
  exact triangle_eq_of_hinge_corners _ _ 0 1 (by decide) (h _) (h _) (h _)

theorem placed_unit_lattice (o : SectionD.BinarySourceAssembly.Output) (N : Nat) (e : W)
    (hP : FootprintAt (refP o) N) (Lay : Nat → Triangle Rat) (fi : Nat → Nat)
    (ord : Nat → Order) (s t : Triangle Rat)
    (hpos : ∀ a, a<1797 → ∀ k : Fin 3, corner (Lay (fi a)) ((ord a).index k)=
      normalize s t (tableCorner (refP o) N e a k)) (a : Nat) (ha : a<1797) (w : Wt) (hw : w∈U3) :
    ∃ z, Grid latticeDen z ∧ normalize s t z=carry (Lay (fi a)) w := by
  obtain ⟨k,hk⟩ := carry_corner (Lay (fi a)) w hw
  let l := (ord a).inverse.index k
  refine ⟨tableCorner (refP o) N e a l,table_corner_grid _ _ _ hP a ha l,?_⟩
  rw [hk,←hpos a ha l]
  simp only [l,inverse_index]

theorem forward_overlap_rejection (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (X Lay : SectionJ.Fib.RLayout) (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (f g : Nat) (hf : f<1797) (hg : g<1797) (hne : f≠g)
    (hov : classifyPair (layoutTri (refP o) (srcN x) e f) (layoutTri (refP o) (srcN x) e g)=.overlap) :
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    ∃ i j, i<CT.trF (Labels.mesh x) m ∧ j<CT.trF (Labels.mesh x) m ∧ i≠j ∧
      Rejection Lay V i j (sideGap x) (rowGap x) := by
  let m := FwdC.fwd (Labels.mesh x) x e σ β
  let fi := exteriorTreeFace x m
  let q := nominalLayout (refP o) (srcN x) e
  obtain ⟨o',s,t,ord,href',hs,hG,hpos,_⟩ :=
    forward_physical_rows x src e σ β hfwd Lay V hD.2
  have oo : o'=o := Option.some.inj (href'.symm.trans href)
  subst o'
  obtain ⟨hx,hd,hσl,hσt,hβ⟩ := hfwd
  have hr := Labels.forward_route x src hx e σ β hd hσl hσt hβ
  have hP := actual_footprint coeffHeight x src hx o href
  have hi (a : Nat) (ha : a<1797) : fi a<CT.trF (Labels.mesh x) m :=
    exterior_tree_lt x src hx m hr a ha
  obtain ⟨_,_,_,_,hccw,_,_⟩ := hD.1
  have hc (a : Nat) (ha : a<1797) : Counterclockwise (q a) :=
    nominal_layout_positive _ _ _ hP hd a ha
  change classifyPair (corners3 (q f)) (corners3 (q g))=.overlap at hov
  obtain ⟨p,hpf,hpg⟩ := FwdT.triSAT _ _ (hc f hf) (hc g hg)
    (classifier_overlap_allFail _ _ (hc f hf) (hc g hg) hov)
  have placed (a : Nat) (ha : a<1797) :
      permute (ord a) (Lay (fi a))=mapTriangle (normalize s t) (q a) :=
    ordered_placed_shape _ _ _ _ _ _ _ _ hpos a ha
  have inside (a : Nat) (ha : a<1797) (hp : Interior (q a) p) :
      Interior (Lay (fi a)) (normalize s t p) := by
    apply (interior_permute (ord a) _ _).mp
    rw [placed a ha]
    exact (interior_map _ (normalize_combination s t) _ _).mpr ⟨p,hp,rfl⟩
  have hfail := interior_allFail _ _ (hccw _ (hi f hf)).2 (hccw _ (hi g hg)).2
    _ (inside _ hf hpf) (inside _ hg hpg)
  refine ⟨fi f,fi g,hi f hf,hi g hg,fun he => hne (exterior_tree_injective x src hx m hr f g hf hg he),?_⟩
  let I := fun p => ∃ z, Grid latticeDen z ∧ normalize s t z=p
  apply allFail_rejection x Lay V _ _ I
    (image_side_reserve _ _ (lattice_side_reserve x) s t hs hG) _ hfail
  have hmem (a : Nat) (ha : a<1797) (w : Wt) (hw : w∈U3) : I (carry (Lay (fi a)) w) :=
    placed_unit_lattice _ _ _ hP _ _ _ _ _ hpos a ha w hw
  intro i hi' w hw
  rcases hi' with rfl|rfl
  · exact hmem _ hf w hw
  · exact hmem _ hg w hw

#print axioms forward_overlap_rejection
end
end ConvexUnfolding.SectionK.ExteriorOverlap
