(* BSIM7_2805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93490437598335 ops=35153087 p=12 *)
Lemma bsim_2805_00 : halts (TM_from_str "1RB0LF_0LC0RA_1RA0RD_1RE---_1LA0RC_0LG0RC_1LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35153103). vm_cast_no_check (eq_refl (Some true)). Qed.
