module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPhysicalOverlap
public import ConvexUnfolding.Nets.TheoremT.ExteriorTightRejection
public import ConvexUnfolding.Nets.TheoremT.ExteriorEdgeCertificate

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transport of all tight signed triangle-edge directions into one rigid frame
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open ConvexUnfolding.RationalDevelopmentCertificate
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.FwdB
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.ExteriorOverlap

noncomputable section

theorem located_index (q : Triangle Rat) (p : Q2) (h : p∈corners3 q) :
    corner q (rowCorner ((corners3 q).idxOf p))=p := by
  have hk := List.idxOf_lt_length_of_mem h
  change (corners3 q).idxOf p<3 at hk
  have hget (i : Fin 3) : corner q i=(corners3 q).getD i.val (0,0) := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl
  rw [hget]
  simp only [rowCorner,Nat.mod_eq_of_lt hk]
  exact getD_idxOf _ _ h

theorem transported_edge_vector (s t : Triangle Rat) (a : Rat) (p r : Q2) :
    linearNormalize s t (scale2 a (sub2 r p))=scale2 a (sub2 (normalize s t r) (normalize s t p)) := by
  have hd : sub2 (normalize s t r) (normalize s t p)=linearNormalize s t (sub2 r p) :=
    normalize_difference s t r p
  rw [hd]
  generalize sub2 r p=v
  unfold linearNormalize frameMap hinge dot det scale2
  apply Prod.ext <;> simp only <;> grind

theorem corner_member (q : Triangle Rat) (k : Fin 3) : corner q k∈corners3 q := by
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp [corners3,corner]

theorem member_corner (q : Triangle Rat) (z : Q2) (h : z∈corners3 q) : ∃ k : Fin 3, z=corner q k := by
  simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem vector_indices (q : Triangle Rat) (d : Q2) (h : FaceVector q d) :
    ∃k∈[0,1,2], ∃ a∈[(-1:Rat),1], d=scale2 a (ExteriorOverlap.edgeDir (corners3 q) k) := by
  obtain ⟨p,hp,r,hr,hn,rfl⟩ := h
  simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at hp hr
  rcases hp with rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl
  all_goals first | exact False.elim (hn rfl) | skip
  all_goals first
    | refine ⟨0,by simp,1,by simp,?_⟩; change _=scale2 1 (sub2 q.b q.a); apply Prod.ext <;> unfold scale2 sub2 <;> grind
    | refine ⟨1,by simp,1,by simp,?_⟩; change _=scale2 1 (sub2 q.c q.b); apply Prod.ext <;> unfold scale2 sub2 <;> grind
    | refine ⟨2,by simp,1,by simp,?_⟩; change _=scale2 1 (sub2 q.a q.c); apply Prod.ext <;> unfold scale2 sub2 <;> grind
    | refine ⟨0,by simp,-1,by simp,?_⟩; change _=scale2 (-1) (sub2 q.b q.a); apply Prod.ext <;> unfold scale2 sub2 <;> grind
    | refine ⟨1,by simp,-1,by simp,?_⟩; change _=scale2 (-1) (sub2 q.c q.b); apply Prod.ext <;> unfold scale2 sub2 <;> grind
    | refine ⟨2,by simp,-1,by simp,?_⟩; change _=scale2 (-1) (sub2 q.a q.c); apply Prod.ext <;> unfold scale2 sub2 <;> grind

theorem tight_vector_mem (s t : Triangle Rat) (p : Q2) (hp : p∈corners3 s ∧ p∈corners3 t)
    (d : Q2) (hv : FaceVector s d ∨ FaceVector t d) (h : SupportsDir s t d) :
    d∈axisDirections (corners3 s) (corners3 t) := by
  rcases hv with v|v
  · obtain ⟨k,hk,a,ha,rfl⟩ := vector_indices _ _ v
    exact supported_axis_mem _ _ p hp _ (by simp) k hk a ha h
  · obtain ⟨k,hk,a,ha,rfl⟩ := vector_indices _ _ v
    exact supported_axis_mem _ _ p hp _ (by simp) k hk a ha h

theorem placed_membership (s t q L : Triangle Rat) (ord : Order)
    (h : ∀ k : Fin 3, corner L (ord.index k)=normalize s t (corner q k)) (z : Q2) :
    z∈corners3 L ↔ ∃ w∈corners3 q, z=normalize s t w := by
  constructor
  · intro hz
    obtain ⟨j,rfl⟩ := member_corner L z hz
    let k := ord.inverse.index j
    exact ⟨corner q k,corner_member q k,by simpa only [k,inverse_index] using h k⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨k,rfl⟩ := member_corner q w hw
    rw [←h k]; exact corner_member _ _

theorem lifted_vector (s t q L : Triangle Rat) (ord : Order)
    (h : ∀ k : Fin 3, corner L (ord.index k)=normalize s t (corner q k))
    (d : Q2) (hd : FaceVector L d) :
    ∃ a∈corners3 q, ∃ b∈corners3 q, a≠b ∧ d=sub2 (normalize s t b) (normalize s t a) := by
  obtain ⟨u,hu,v,hv,hn,rfl⟩ := hd
  obtain ⟨a,ha,rfl⟩ := (placed_membership s t q L ord h _).mp hu
  obtain ⟨b,hb,rfl⟩ := (placed_membership s t q L ord h _).mp hv
  exact ⟨a,ha,b,hb,fun eq => hn (eq ▸ rfl),rfl⟩

theorem transport_tight_axis (s t A B L M : Triangle Rat) (hs : Nondegenerate s) (hg : RootGram s t)
    (oA oB : Order) (hA : ∀ k : Fin 3, corner L (oA.index k)=normalize s t (corner A k))
    (hB : ∀ k : Fin 3, corner M (oB.index k)=normalize s t (corner B k))
    (p : Q2) (hp : p∈corners3 A ∧ p∈corners3 B)
    (d : Q2) (hd : FaceVector L d ∨ FaceVector M d) (hdir : SupportsDir L M d) :
    ∃ v∈axisDirections (corners3 A) (corners3 B), ∀ U,
      (orient t.a t.b t.c/orient s.a s.b s.c)*det2 (linearNormalize s t v) U=det2 d U := by
  let χ := orient t.a t.b t.c/orient s.a s.b s.c
  have hχ : χ=1 ∨ χ= -1 := normalize_sign s t hs hg
  have form : ∃ a b, ((a∈corners3 A ∧ b∈corners3 A) ∨ (a∈corners3 B ∧ b∈corners3 B)) ∧
      a≠b ∧ d=sub2 (normalize s t b) (normalize s t a) := by
    rcases hd with hd|hd
    · obtain ⟨a,ha,b,hb,hn,he⟩ := lifted_vector _ _ _ _ _ hA _ hd
      exact ⟨a,b,Or.inl ⟨ha,hb⟩,hn,he⟩
    · obtain ⟨a,ha,b,hb,hn,he⟩ := lifted_vector _ _ _ _ _ hB _ hd
      exact ⟨a,b,Or.inr ⟨ha,hb⟩,hn,he⟩
  obtain ⟨a,b,hab,hn,rfl⟩ := form
  let v := sub2 b a
  have hvec (Q : Triangle Rat) (hm : a∈corners3 Q ∧ b∈corners3 Q) : FaceVector Q (scale2 χ v) := by
    rcases hχ with e|e
    · exact ⟨a,hm.1,b,hm.2,hn,by rw [e]; apply Prod.ext <;> unfold scale2 v sub2 <;> grind⟩
    · exact ⟨b,hm.2,a,hm.1,Ne.symm hn,by rw [e]; apply Prod.ext <;> unfold scale2 v sub2 <;> grind⟩
  have ht : SupportsDir A B (scale2 χ v) := by
    intro x hx y hy
    have ex := (placed_membership s t A L oA hA _).mpr ⟨x,hx,rfl⟩
    have ey := (placed_membership s t B M oB hB _).mpr ⟨y,hy,rfl⟩
    have hh := hdir _ ex _ ey
    rw [normalized_four s t hs hg] at hh
    change 0≤χ*det2 v (sub2 y x) at hh
    simp only [det2,scale2] at hh ⊢; grind
  refine ⟨scale2 χ v,tight_vector_mem A B p hp _ (hab.imp (hvec A) (hvec B)) ht,?_⟩
  intro U
  change χ*det2 (linearNormalize s t (scale2 χ (sub2 b a))) U=_
  rw [transported_edge_vector]
  rcases hχ with he|he <;> rw [he] <;> unfold det2 scale2 <;> grind

theorem transport_tight_rows (s t A B L M : Triangle Rat) (hs : Nondegenerate s) (hg : RootGram s t)
    (oA oB : Order) (hA : ∀ k : Fin 3, corner L (oA.index k)=normalize s t (corner A k))
    (hB : ∀ k : Fin 3, corner M (oB.index k)=normalize s t (corner B k))
    (p : Q2) (hp : p∈corners3 A ∧ p∈corners3 B) (U : Q2) (dr : Rat)
    (h : ∀ d∈axisDirections (corners3 A) (corners3 B),
      (orient t.a t.b t.c/orient s.a s.b s.c)*det2 (linearNormalize s t d) U< -dr) :
    TightNegative L M U dr := by
  intro d hd hdir
  obtain ⟨v,hv,he⟩ := transport_tight_axis s t A B L M hs hg oA oB hA hB p hp d hd hdir
  rw [←he]
  exact Rat.le_of_lt (h v hv)

#print axioms transport_tight_rows
end
end ConvexUnfolding.SectionK.ExteriorSAT
