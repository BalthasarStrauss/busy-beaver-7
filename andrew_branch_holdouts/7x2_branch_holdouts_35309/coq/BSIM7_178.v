(* BSIM7_178.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12470684037 ops=479867 p=12 *)
Lemma bsim_178_00 : halts (TM_from_str "1RB---_1RC1LD_1RD0RC_1LE0LF_0LB1LE_1LG0RB_0LE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479883). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12470684037 ops=479867 p=12 *)
Lemma bsim_178_01 : halts (TM_from_str "1RB---_1RC1LD_1RD0RC_1LE0LF_0LB1LE_1LG0RB_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479883). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12470684037 ops=479867 p=12 *)
Lemma bsim_178_02 : halts (TM_from_str "1RB---_1RC1LD_1RD0RC_1LE0LF_0LB1LE_1LG0RB_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479883). vm_cast_no_check (eq_refl (Some true)). Qed.
