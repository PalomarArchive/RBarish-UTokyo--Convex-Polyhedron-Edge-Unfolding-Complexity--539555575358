module
public import ConvexUnfolding.Nets.Heights.LocaliseValues
public import ConvexUnfolding.Nets.Tables.ReliefPacketStrain

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# One common denominator for all gradients of each unit hat

Each of the 561 upper faces receives a gradient from the original three
subtriangles of its birth, or zero. The three gradients together have a
1,212-bit common denominator and their coordinates are smaller than
two to the power 168. Every reflected lower face has zero gradient.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase

def seedDen (j : Nat) := (List.range 3).foldl (fun d m =>
  let g := gseed j m
  Nat.lcm d (Nat.lcm g.1.den g.2.den)) 1

def smallSlope (D : Nat) (g : Q2) : Prop :=
  (g.1.den∣D ∧ g.2.den∣D) ∧
    ((-(2^168:Rat)≤g.1 ∧ g.1≤2^168) ∧ (-(2^168:Rat)≤g.2 ∧ g.2≤2^168))
instance (D : Nat) (g : Q2) : Decidable (smallSlope D g) := by unfold smallSlope; infer_instance

private def slopeCheck (j : Nat) : Bool :=
  let s := subM.getD j []
  let sp := spM.getD j 0
  let s0 := s.getD 0 0
  let s1 := s.getD 1 0
  let s2 := s.getD 2 0
  let d := seedDen j
  decide (0<d ∧ d<2^1212) && (List.range 3).all (fun m => decide (smallSlope d (gseed j m))) &&
    upperLit.all (fun f => noneInM f sp || allInM f s0 || allInM f s1 || allInM f s2)

private def slopeChecks (a n : Nat) : Bool := (List.range' a n).all slopeCheck

set_option maxRecDepth 10000 in
private theorem slopes_0 : slopeChecks 0 17=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem slopes_17 : slopeChecks 17 17=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem slopes_34 : slopeChecks 34 17=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem slopes_51 : slopeChecks 51 17=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem slopes_68 : slopeChecks 68 17=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem slopes_85 : slopeChecks 85 17=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem slopes_102 : slopeChecks 102 17=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem slopes_119 : slopeChecks 119 17=true := by decide +kernel

private theorem slope_checked (j : Nat) (hj : j<136) : slopeCheck j=true := by
  have useChunk (a : Nat) (hc : slopeChecks a 17=true) (hl : a≤j) (hu : j<a+17) :=
    List.all_eq_true.mp hc j (List.mem_range'_1.mpr ⟨hl,hu⟩)
  by_cases h0 : j<17
  · exact useChunk 0 slopes_0 (by omega) h0
  by_cases h17 : j<34
  · exact useChunk 17 slopes_17 (by omega) h17
  by_cases h34 : j<51
  · exact useChunk 34 slopes_34 (by omega) h34
  by_cases h51 : j<68
  · exact useChunk 51 slopes_51 (by omega) h51
  by_cases h68 : j<85
  · exact useChunk 68 slopes_68 (by omega) h68
  by_cases h85 : j<102
  · exact useChunk 85 slopes_85 (by omega) h85
  by_cases h102 : j<119
  · exact useChunk 102 slopes_102 (by omega) h102
  exact useChunk 119 slopes_119 (by omega) hj

theorem seed_grid (j : Nat) (hj : j<136) :
    (0<seedDen j ∧ seedDen j<2^1212) ∧
      (∀ m, m<3 → smallSlope (seedDen j) (gseed j m)) ∧
      (∀ f, f∈upperLit → classOK j f=true) := by
  have h := slope_checked j hj
  simp only [slopeCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

private def slope3 (a b c : Q2) (u v w : Rat) : Q2 :=
  let s := sub2 b a
  let t := sub2 c a
  let d := det2 s t
  (((v-u)*t.2-(w-u)*s.2)/d,(s.1*(w-u)-t.1*(v-u))/d)

private theorem upper_point (P : Nat → Q2) (N : Nat) (e : W)
    (q : Nat) (hq : q<561) (k : Fin 3) :
    corner (nominalLayout P N e q) k=P (Labels.labelAt (F0 q) k) := by
  rw [upper_nominal_corner P N e q hq k,X1H.extFaces_getD N q (by omega),labelAt_shift,
    sh_small (upper_small q hq k)]

private theorem upper_height (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : W)
    (q : Nat) (hq : q<561) (k : Fin 3) :
    nominalHeight P H N e q k=H (Labels.labelAt (F0 q) k) := by
  rw [nominal_height_template _ _ _ _ q (by omega),sh_small (upper_small q hq k)]

theorem capG_upper (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : W) (q : Nat) (hq : q<561) :
    capG P H N (layoutOf P N e) q=gradient P H (F0 q) := by
  let t := nominalLayout P N e q
  let h := nominalHeight P H N e q
  change slope3 (corner t 0) (corner t 1) (corner t 2) (h 0) (h 1) (h 2)=_
  simp only [t,h,upper_point P N e q hq,upper_height P H N e q hq]
  rfl

theorem unit_gradient_bound (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (j : Nat) (hj : j<136) (q : Nat) (hq : q<1797) :
    smallSlope (seedDen j) (capG P (reliefResponse j) N (layoutOf P N e) q) := by
  have zero : smallSlope (seedDen j) (0,0) := by
    unfold smallSlope
    exact ⟨⟨Nat.one_dvd _,Nat.one_dvd _⟩,by decide +kernel⟩
  by_cases h : q<561
  · have hfp := points_of_footprint P N hP
    have hnd : Nondeg P (F0 q) := by
      have hf := faceOK_at q hq
      change Ext.faceOK q (F0 q)=true at hf
      simp only [Ext.faceOK,Bool.and_eq_true,h,ite_true,decide_eq_true_eq] at hf
      obtain ⟨⟨⟨h0,h1⟩,h2⟩,hn⟩ := hf
      unfold Nondeg
      rw [hfp (F0 q).1 (upper_small q h 0),hfp (F0 q).2.1 (upper_small q h 1),hfp (F0 q).2.2 (upper_small q h 2)]
      exact Rat.ne_of_gt (fpPt_det_pos _ _ _ h0 h1 h2 hn)
    have hs := seed_grid j hj
    rw [capG_upper P _ N e q h,face_grad P hfp j hj (val_at j hj) _ hnd
      (hs.2.2 _ (upper_in_literal q h))]
    unfold gAssign
    split
    · exact zero
    · split
      · exact hs.2.1 0 (by decide)
      · split
        · exact hs.2.1 1 (by decide)
        · exact hs.2.1 2 (by decide)
  · have hz (k : Fin 3) : nominalHeight P (reliefResponse j) N e q k=0 :=
      (nominal_height_template P _ N e q hq k).trans
        (reliefResponse_off j hj _ (support_off j hj _ (lower_shifted_off N q (by omega) hq k)))
    have hg : capG P (reliefResponse j) N (layoutOf P N e) q=(0,0) :=
      Ext.gradient_zero _ _ _ (hz 0) (hz 1) (hz 2)
    rwa [hg]

#print axioms seed_grid
#print axioms unit_gradient_bound
end ConvexUnfolding.SectionK.ReliefPackets
