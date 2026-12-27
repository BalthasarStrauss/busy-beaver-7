(* BSIM7_2746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67084857882 ops=30028249 p=12 *)
Lemma bsim_2746_00 : halts (TM_from_str "1RB0LF_1RC0RC_1LD1RB_0LB1LE_1LA1RE_0LG0LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30028265). vm_cast_no_check (eq_refl (Some true)). Qed.
