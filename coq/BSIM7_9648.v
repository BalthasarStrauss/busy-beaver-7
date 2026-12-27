(* BSIM7_9648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67752529191883 ops=28200824 p=12 *)
Lemma bsim_9648_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LB_1RB0RD_0LF1LG_0LA0LC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28200840). vm_cast_no_check (eq_refl (Some true)). Qed.
