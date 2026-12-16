module
public import ConvexUnfolding.Nets.Tables.ReliefWindingBasis
public import ConvexUnfolding.Nets.Tables.ReliefWindingComponents

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Nominal fields as sums along the actual retained paths
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ReliefWalk

set_option maxRecDepth 12000

def basisStepLaw (P : Nat → Q2) (N : Nat) (e : W) (s : Nat → Fin 7) : Prop :=
  ∀ h∈selectedHinges N e (layoutOf P N e), ∀ b, b<4 →
    basisPair P N e b h.2.1=addTriple (basisPair P N e b h.1)
      (addTriple (subTriple (potential (s h.2.1) h.2.1 b) (potential (s h.1) h.1 b))
        (correction (faceId s h.1) (faceId s h.2.1) b))

theorem reverse_correction (d p : Q2) (b u v : Nat) :
    killProjection d p (correction v u b)= -killProjection d p (correction u v b) := by
  rw [correction_projection d p b (v,u),correction_projection d p b (u,v)]
  rw [psum_congr 29 _ (fun i => (-1)*((signOf (u,v) i:Rat)*killProjection d p (generator i b)))
    (fun i _ => by
      have eq := sign_flip (u,v) i
      change signOf (v,u) i= -signOf (u,v) i at eq
      rw [eq,Rat.intCast_neg]; grind),psum_mul]
  grind

def residual (P : Nat → Q2) (N : Nat) (e : W) (b v : Nat) (d p : Q2) :=
  killProjection d p (subTriple (basisPair P N e b (v%1797)) (potential (v/1797) (v%1797) b))

theorem residual_step {P N e s} (law : basisStepLaw P N e s) (j b : Nat) (hb : b<4) (d p : Q2)
    (u v : Nat) (step : placedAdj P N e s j u v) :
    residual P N e b v d p=residual P N e b u d p+killProjection d p (correction u v b) := by
  obtain ⟨f,g,rfl,rfl,hf,hg,_,_,hinge,hm,jo⟩ := step
  have ex := law hinge hm b hb
  simp only [residual,faceId_mod s f hf,faceId_mod s g hg,faceId_div s f hf,faceId_div s g hg,kill_sub]
  have projected := congrArg (killProjection d p) ex
  simp only [kill_add,kill_sub] at projected
  rcases jo with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · grind
  · rw [reverse_correction d p b (faceId s hinge.1) (faceId s hinge.2.1)]; grind

theorem trail_model {P N e s j r q es} (h : Trail (placedAdj P N e s j) r q es) :
    Reach (ModelAdj P N e) (r%1797) (q%1797) := by
  induction h with
  | start => exact .refl
  | step _ he _ ih =>
    obtain ⟨f,g,rfl,rfl,hf,hg,_,_,hm⟩ := he
    rw [faceId_mod _ _ hg]; rw [faceId_mod _ _ hf] at ih
    exact .step ih hm

theorem trail_kinematics {P N e s} (hN : 0<N) (hP : FootprintAt P N) (hd : decode N e=true)
    (hs : ChartData P N e s) (law : basisStepLaw P N e s) (b : Nat) (hb : b<4)
    (slopes : ∀ q, q<1797 → capG P (templateLift N (basicHeight b)) N (layoutOf P N e) q=slope (s q) q b)
    (d p : Q2) (f c : Nat) (hf : f<1797) (hc : c<3) (i : Fin 3) (corner : tableCorner P N e f i=p)
    (es : List Edge) (trail : Trail (placedAdj P N e s (s f)) (faceId s (bridgeFace c)) (faceId s f) es) :
    det2 d (basisValue P N e b f i)=det2 d (atPoint (s f) f c b p)+
      psum 29 (fun a => (coefficient es a:Rat)*killProjection d p (generator a b)) := by
  let root := bridgeFace c
  have hup := port_faces_upper c hc
  have hlt : root<1797 := Nat.lt_trans hup (by decide)
  have sh : (s root).val=6 := ((hs root hlt).1).mpr hup
  have hr := bridge_as_id c hc
  have hG := slopes root hlt
  have matched : slope (s root) root b=slope 6 (rootId c) b := by rw [sh,hr]
  have hroot := basis_root P N e hN hP hd c b hc (hG.trans matched)
  have eq := telescope_coefficients trail d p b (fun v => residual P N e b v d p) (residual_step law (s f) b hb d p)
  change residual P N e b (faceId s f) d p=residual P N e b (faceId s root) d p+_ at eq
  simp only [residual,faceId_mod s f hf,faceId_mod s root hlt,faceId_div s f hf,faceId_div s root hlt,kill_sub] at eq
  rw [show basisPair P N e b root=rootField c b from hroot,sh,show root=rootId c from hr.symm] at eq
  rw [basis_value_at,slopes f hf,corner]
  have alg (G : Q2) (K : Rat × Q2) : det2 d (rigidAt G K p)=det2 d (HGT.strain G p)+killProjection d p K := by
    dsimp only [rigidAt,killProjection,det2,add2]; grind
  simp only [atPoint,alg,kill_add,kill_sub]
  grind

#print axioms trail_kinematics
end ConvexUnfolding.SectionK.ReliefPackets.Winding
