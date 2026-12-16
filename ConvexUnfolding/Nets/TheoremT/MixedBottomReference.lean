module
public import ConvexUnfolding.Nets.TheoremT.MixedBottomSupportTable
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryReference
public import ConvexUnfolding.Nets.Unfoldings.SourceRadialGeometry

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The same free column parameter can test any source corner while the last
column height of the bottom cap stays fixed. Exterior points are constant
in both parameters. This realizes the finite supporting-side census on
every positive source size.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.SourcePairs ConvexUnfolding.SectionK.SourceSpokes
open ConvexUnfolding.SectionK.ExteriorGrid

def UnitParameter (u : Rat) : Prop := 0≤u ∧ u≤1

theorem bottom_model (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (e : W) (hd : SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e=true) (g : Nat) (hg : g<561) :
    let N := srcN x
    let P := refP o
    let B := face N P (2*N)
    let E := nominalLayout P N e g
    ∃ v, UnitParameter v ∧
      (∀ u (k : Fin 3), corner B k=point (capColumn k.val) u v) ∧
      (∀ u (k : Fin 3), corner E k=point (fixedColumn g k.val) u v) ∧
      (∀ j, j<N → ∃ u, UnitParameter u ∧ P (285+j)=point (site 4) u v) ∧
      (∀ r a, r<2 → a<N → ∀ k : Fin 3,
        label N (sideFace N r a) k=r ∨ ∃ j, j∈[2,3,4] ∧ ∃ u, UnitParameter u ∧
          corner (face N P (sideFace N r a)) k=point (site j) u v) := by
  intro N P B E
  let T := srcT x
  let L := compressionBits (coeffHeight x)
  let v := parameter N T L (N-1)
  obtain ⟨_,_,hN,hT,hn,ht,_⟩ := reference_source_data coeffHeight x src hx o href
  rw [hN] at hn; rw [hT] at ht
  obtain ⟨p0,p1,p2⟩ := reference_roots coeffHeight x src hx o href
  have srcp (j : Nat) (hj : j<N) : P (285+j)=(1/2,literalSourceY N T L j) := by
    simpa only [hN,hT] using Fib.SPos.refP_source coeffHeight x src hx o href j (by rw [hN]; exact hj)
  have col (j : Nat) (hj : j<N) : ∃ u, UnitParameter u ∧ P (285+j)=point (site 4) u v := by
    refine ⟨parameter N T L j,parameter_bounds _ _ _ _ ht (by omega) hn,?_⟩
    rw [srcp j hj,(site_points _ v).2.2.2.2.1,parameter_ordinate]
  have hv : UnitParameter v := parameter_bounds N T L (N-1) ht (by omega) hn
  have pbase (u : Rat) : P (284+N)=point (site 5) u v := by
    rw [show 284+N=285+(N-1) by omega,srcp (N-1) (by omega),(site_points u v).2.2.2.2.2]
    change _=(1/2,centerY-centerY/1000000+centerY/1000000*parameter N T L (N-1))
    rw [parameter_ordinate]
  have ff := actual_footprint coeffHeight x src hx o href
  obtain ⟨m,hm,_,pts⟩ := ExteriorAtlas.table_corner_placement _ _ e ff hd g (by omega)
  refine ⟨v,hv,?_,?_,col,?_⟩
  · intro u k
    rw [corner_face,label,gen_base N hn]
    obtain ⟨h0,h1,_⟩ := site_points u v
    rcases fin3_cases k with rfl|rfl|rfl
    · exact p0.trans h0.symm
    · exact p1.trans h1.symm
    · exact pbase u
  · intro u k
    rw [show corner E k=tableCorner _ _ e g k from nominal_corner_table ..,fixedColumn,exterior_points,
      show tabLabels g=F0 g from lkF g,←(hm.mpr hg)]
    exact (pts k).2
  · intro r a hr ha k
    let IsColumn := fun z => ∃ j, j∈[2,3,4] ∧ ∃ u, UnitParameter u ∧ P z=point (site j) u v
    have source (j : Nat) (hj : j<N) : IsColumn (285+j) := ⟨4,by decide,col j hj⟩
    have prev : IsColumn (prevLabel a) := by
      cases a with
      | zero =>
        exact ⟨2,by decide,0,by unfold UnitParameter; decide,p2.trans (site_points 0 v).2.2.1.symm⟩
      | succ j => rw [prev_next]; exact source j (by omega)
    rw [corner_face]
    have hr01 : r=0 ∨ r=1 := by omega
    rcases hr01 with rfl|rfl
    · simp only [sideFace,ha,ite_true,Nat.add_zero,label,gen_left N a ha]
      rcases fin3_cases k with rfl|rfl|rfl
      · exact Or.inr prev
      · exact Or.inl rfl
      · exact Or.inr (source a ha)
    · simp only [sideFace,ha,ite_true,label,gen_right N a ha]
      rcases fin3_cases k with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr prev
      · exact Or.inr (source a ha)

#print axioms bottom_model
end ConvexUnfolding.SectionK.MixedFaces
