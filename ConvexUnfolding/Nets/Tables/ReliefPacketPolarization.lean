module
public import ConvexUnfolding.Nets.Tables.ReliefPacketForest
public import ConvexUnfolding.Nets.Tables.ReliefPacketContacts
public import ConvexUnfolding.Nets.TheoremT.ExteriorActualRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Polarization on the three actual nominal components

A combination of four nominal fields with polarized edge strains equals
the common relief displacement at each corner. At a row's common corner
the displacement cancels from its directional determinant.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def mix (u v w t : Q2) : Q2 := sub2 (add2 u v) (add2 w t)

set_option maxRecDepth 12000

theorem bridge_response_zero (P : Nat → Q2) (N : Nat) (e : W) (j : Nat) (hj : j<136)
    (i : Nat) (hi : i<3) (k : Fin 3) : nominalHeight P (reliefResponse j) N e (bridgeFace i) k=0 := by
  have hq := port_faces_upper i hi
  change SectionJ.TheoremT.tableHeight _ _ _ _ _ _=0
  rw [SectionJ.TheoremT.table_height_original P _ N e (bridgeFace i) (Nat.lt_trans hq (by decide)) k,port_exterior_labels N i hi]
  apply reliefResponse_off j hj
  apply support_off j hj
  left
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> decide

theorem polarized_row (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (nu : Rat) (O : Q2)
    (A B C D F : Nat → Rat) (j : Nat) (hj : j<136) (z : Rat)
    (hF : AffineOn P F (regM.getD j 0))
    (hsq : ∀ u v, let d := fun K : Nat → Rat => K v-K u
      d A*d A+d B*d B-d C*d C-d D*d D=2*z*d F*d (reliefResponse j))
    (hroot : ∀ i, i<3 → ∀ k : Fin 3, let h := fun K => nominalHeight P K N e (bridgeFace i) k
      h A=h C ∧ h B=h D)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    rowValue P A nu O N e f g r+rowValue P B nu O N e f g r=
      rowValue P C nu O N e f g r+rowValue P D nu O N e f g r := by
  let U := fun K => nominalCorners P K nu O N e
  let H := fun K => nominalHeight P K N e
  let K := reliefResponse j
  obtain ⟨v,hv⟩ := product_strain P F j hj hF N e
  let V := fun q k => sub2 (mix (U A q k) (U B q k) (U C q k) (U D q k)) (scale2 (z*H K q k) v)
  have strain (q : Nat) (hq : q<1797) (a b : Fin 3) :
      dot (sub (corner (nominalLayout P N e q) b) (corner (nominalLayout P N e q) a)) (sub (V q b) (V q a))=0 := by
    let p := sub2 (corner (nominalLayout P N e q) b) (corner (nominalLayout P N e q) a)
    let d := fun K => H K q b-H K q a
    have S (K : Nat → Rat) : 2*dot2 p (sub2 (U K q b) (U K q a))=d K*d K := by
      have hn := nominalCorners_strain P K nu O N e hP hd q hq a b
      simpa only [p,d,U,H,dot,sub,dot2,sub2,Rat.zero_mul,Rat.add_zero] using hn
    have htab := hsq (lorig N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) a.val))
      (lorig N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) q) b.val))
    change d A*d A+d B*d B-d C*d C-d D*d D=2*z*d F*d K at htab
    have hprod := hv q hq a b
    change dot2 p (sub2 (scale2 (H K q b) v) (scale2 (H K q a) v))=d F*d K at hprod
    change dot2 p (sub2 (V q b) (V q a))=0
    have ha := S A; have hb := S B; have hc := S C; have hd' := S D
    simp only [V,mix,dot2,sub2,add2,scale2] at ha hb hc hd' hprod ⊢
    grind
  have glue : SelectedCornerGlued P N e V := by
    intro h hm a b he hab
    have hg (J : Nat → Rat) := nominal_glued P J N hN e hP hd nu O h hm a b he hab
    have hh : H K h.2.1 b=H K h.1 a := congrArg (lH K N (layoutOf P N e)) he.symm
    simp only [V,U,hg A,hg B,hg C,hg D,hh]
  have root (i : Nat) (hi : i<3) (k : Fin 3) : V (bridgeFace i) k=(0,0) := by
    have ha := bridge_value_congr P A C N hN e hd nu O i hi (fun a => (hroot i hi a).1) k
    have hb := bridge_value_congr P B D N hN e hd nu O i hi (fun a => (hroot i hi a).2) k
    simp only [V,U,H,K,ha,hb,bridge_response_zero P N e j hj i hi k,mix,sub2,add2,scale2]
    apply Prod.ext <;> dsimp only <;> grind
  have value := zero_on_decoded_forest P N hN e hP hd V strain glue root
  obtain ⟨hf,hg,ha,hb,hcommon,_⟩ := isRow_geometry P N e hP f g r hr
  let a : Fin 3 := ⟨r.1,ha⟩
  let b : Fin 3 := ⟨r.2.1,hb⟩
  have he : SectionJ.TheoremT.tableCorner P N e f a=SectionJ.TheoremT.tableCorner P N e g b := by
    rw [←nominal_corner_table,←nominal_corner_table,located_corner,located_corner]
    exact hcommon
  have hK := equal_corner_response P N e hP hd f g hf hg a b he j hj
  change H K f a=H K g b at hK
  have hfa := value f hf a
  have hgb := value g hg b
  have hx := congrArg Prod.fst hfa; have hy := congrArg Prod.snd hfa
  have kx := congrArg Prod.fst hgb; have ky := congrArg Prod.snd hgb
  unfold rowValue
  change det2 r.2.2 (sub2 (U A g b) (U A f a))+det2 r.2.2 (sub2 (U B g b) (U B f a))=
    det2 r.2.2 (sub2 (U C g b) (U C f a))+det2 r.2.2 (sub2 (U D g b) (U D f a))
  simp only [V,mix,det2,sub2,add2,scale2,hK] at hx hy kx ky ⊢
  grind

#print axioms polarized_row
end ConvexUnfolding.SectionK.ReliefPackets
