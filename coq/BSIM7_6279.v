(* BSIM7_6279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38928843761 ops=23653527 p=12 *)
Lemma bsim_6279_00 : halts (TM_from_str "1RB1RA_0LC0RE_1RF1LD_1RB1LG_0LC1RD_1RE---_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23653543). vm_cast_no_check (eq_refl (Some true)). Qed.
