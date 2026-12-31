(* BSIM7_16916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18779824768 ops=22063894 p=6 *)
Lemma bsim_16916_00 : halts (TM_from_str "1RB1LF_1RC0RG_1RD0RA_1RE0RB_1LC0LE_0LE---_0RC1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22063910). vm_cast_no_check (eq_refl (Some true)). Qed.
