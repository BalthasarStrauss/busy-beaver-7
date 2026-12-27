(* BSIM7_9823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61130532623407 ops=43060429 p=7 *)
Lemma bsim_9823_00 : halts (TM_from_str "1RB0RC_1LB1RC_1RD0LC_1RE---_0RF1RE_0RG0RA_0RB1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 43060445). vm_cast_no_check (eq_refl (Some true)). Qed.
