(* BSIM7_11411.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134998485149725 ops=47275060 p=12 *)
Lemma bsim_11411_00 : halts (TM_from_str "1RB0LD_1LC0RB_0LF1LD_1RE0LG_1RA0RC_0RD---_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47275076). vm_cast_no_check (eq_refl (Some true)). Qed.
