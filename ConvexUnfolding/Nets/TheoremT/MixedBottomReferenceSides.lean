module
public import ConvexUnfolding.Nets.Heights.WordPrograms
public import ConvexUnfolding.Nets.TheoremT.MixedBottomReference

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

On each of the six literal sides, either a reference corner excludes
the side or it supports every nonroot source corner with the paid
reference margin and the positive projection used in the source walk.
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

theorem bottom_face_range (r g : Nat) (hg : g∈bottomFaces r) : g<561 := by
  by_cases h : r=0 <;> simp only [bottomFaces,h,ite_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at hg <;> omega

private theorem fixed_end_values (r g c i : Nat) (h : goodSupport r g c i) (u v : Rat) :
    point (fromSide g c i) u v=point (fromSide g c i) 0 0 ∧
      point (fromSide g c ((i+1)%3)) u v=point (fromSide g c ((i+1)%3)) 0 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,_⟩
  · exact ⟨(site_points u v).1.trans (site_points 0 0).1.symm,
      (site_points u v).2.1.trans (site_points 0 0).2.1.symm⟩
  · simp only [fromSide,show ¬(1:Nat)=0 by decide,ite_false,fixedColumn,exterior_points,and_self]

theorem bottom_reference_sides (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (e : W) (hd : SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e=true)
    (r g a c : Nat) (hr : r<2) (hg : g∈bottomFaces r) (ha : a<srcN x) (hc : c<2) (i : Fin 3) :
    let N := srcN x
    let P := refP o
    let B := face N P (2*N)
    let E := nominalLayout P N e g
    let S := face N P (sideFace N r a)
    let A := if c=0 then B else E
    let Q := if c=0 then E else B
    let p := corner A i
    let q := corner A (ccNext i)
    (∃ j : Fin 3, sideGap x≤orient p q (corner Q j)) ∨
      (orient p q (P r)=0 ∧
      (∀ k : Fin 3, label N (sideFace N r a) k≠r → sideGap x≤onSourceSide c*orient p q (corner S k)) ∧
      ∀ j, j<N → 1/32≤rootSign r*onSourceSide c*dot (sub q p) (sub (P (285+j)) (P r))) := by
  intro N P B E S A Q p q
  have upper := bottom_face_range r g hg
  obtain ⟨v,hv,base,ext,col,srcs⟩ := bottom_model x src hx o href e hd g upper
  have npos := Val.srcN_pos x src hx
  have tpos := ReliefSelection.Programs.srcT_pos hx
  let D := referenceDen x
  have dpos : 0<D := Rat.mul_pos base_pos (factor_pos npos tpos _)
  have bg (k : Fin 3) : Grid D (corner B k) := source_corner_grid x src hx o href _ (by omega) k
  have eg (k : Fin 3) : Grid D (corner E k) := by
    rw [show corner E k=tableCorner _ _ e g k from nominal_corner_table ..]
    exact exterior_corner_combined x src hx o href e g (by omega) k
  have grA (k : Fin 3) : Grid D (corner A k) := by dsimp only [A]; split <;> first | exact bg _ | exact eg _
  have grQ (k : Fin 3) : Grid D (corner Q k) := by dsimp only [Q]; split <;> first | exact bg _ | exact eg _
  have grS (k : Fin 3) : Grid D (corner S k) :=
    source_corner_grid x src hx o href _ (by dsimp [sideFace,N]; split <;> omega) k
  have gap (u w z : Point Rat) (gu : Grid D u) (gw : Grid D w) (gz : Grid D z) (hp : 0<orient u w z) :
      sideGap x≤orient u w z := Rat.le_trans (paid_side x npos tpos) (det_gap dpos (grid_sub gw gu) (grid_sub gz gu) hp)
  have apos (u : Rat) (k : Fin 3) : corner A k=point (fromSide g c k.val) u v := by
    dsimp only [A,fromSide]; split <;> first | exact base _ _ | exact ext _ _
  have qpos (u : Rat) (k : Fin 3) : corner Q k=point (acrossSide g c k.val) u v := by
    dsimp only [Q,acrossSide]; split <;> first | exact base _ _ | exact ext _ _
  rcases lower_candidate r g c i.val hr hg hc i.isLt with ⟨ok,accepted⟩|⟨_,rejected⟩
  · right
    have nums := _root_.of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2
    have ap (u : Rat) : p=point (fromSide g c i.val) u v := apos u i
    have aq (u : Rat) : q=point (fromSide g c ((i.val+1)%3)) u v := apos u (ccNext i)
    have hP := reference_roots coeffHeight x src hx o href
    have hpr : P r=rootPoint r := by
      have hh : r=0 ∨ r=1 := by omega
      rcases hh with rfl|rfl
      · exact hP.1
      · exact hP.2.1
    have e0 := fixed_end_values r g c i.val ok 0 v
    have p0 := (ap 0).trans e0.1
    have q0 := (aq 0).trans e0.2
    refine ⟨by rw [p0,q0,hpr]; exact nums.2.2,?_,?_⟩
    · intro k hnk
      obtain ⟨j,hj,u,hu,pt⟩ := (srcs r a hr ha k).resolve_left hnk
      have mem : j∈[2,3,4,5] := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢; omega
      have pos : 0<onSourceSide c*orient p q (corner S k) := by
        rw [ap u,aq u,pt]; exact lower_separates_column _ _ _ _ _ accepted mem _ _ hu hv
      by_cases h : c=0
      · simp only [onSourceSide,h,ite_true,Rat.one_mul] at pos ⊢
        exact gap p q _ (grA i) (grA (ccNext i)) (grS k) pos
      · have neg : -orient p q (corner S k)=orient q p (corner S k) := by unfold orient; grind only
        simp only [onSourceSide,h,ite_false,Rat.neg_mul,Rat.one_mul,neg] at pos ⊢
        exact gap q p _ (grA (ccNext i)) (grA i) (grS k) pos
    · intro j hj
      obtain ⟨u,hu,pt⟩ := col j hj
      change P (285+j)=point (site 4) u v at pt
      rw [pt,(site_points u v).2.2.2.2.1,hpr,p0,q0]
      exact lower_projection_column r g c i.val accepted u hu
  · left
    obtain ⟨j,hj,hp⟩ := lower_rejects _ _ _ rejected 0 v (by decide) hv
    have jb : j<3 := by simp only [corner3,List.mem_cons,List.not_mem_nil,or_false] at hj; omega
    let z : Fin 3 := ⟨j,jb⟩
    refine ⟨z,gap p q _ (grA i) (grA (ccNext i)) (grQ z) ?_⟩
    change 0<orient (corner A i) (corner A (ccNext i)) (corner Q z)
    rw [apos 0 i,apos 0 (ccNext i),qpos 0 z]
    exact hp

#print axioms bottom_reference_sides
end ConvexUnfolding.SectionK.MixedFaces
