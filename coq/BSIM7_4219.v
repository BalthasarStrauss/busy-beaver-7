(* BSIM7_4219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18464700514948 ops=28190296 p=12 *)
Lemma bsim_4219_00 : halts (TM_from_str "1RB1LD_0RC---_0RD0LF_1RE1RC_0LF0RB_0LG1LE_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28190312). vm_cast_no_check (eq_refl (Some true)). Qed.
