(* BSIM7_11225.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22986639395439 ops=46613954 p=8 *)
Lemma bsim_11225_00 : halts (TM_from_str "1RB0LG_1LC0LE_1RD1RC_1LE0RC_1RF1LB_0LA---_1RG1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46613970). vm_cast_no_check (eq_refl (Some true)). Qed.
