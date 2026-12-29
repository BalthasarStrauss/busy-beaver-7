(* BSIM7_238.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13580171012 ops=500363 p=12 *)
Lemma bsim_238_00 : halts (TM_from_str "1RB---_1RC0LA_0RD0RC_1LE1LB_0LF0LB_1LG0RD_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13580171012 ops=500363 p=12 *)
Lemma bsim_238_01 : halts (TM_from_str "1RB---_1RC0LA_0RD0RC_1LE1LG_0LF0LB_1LG0RD_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13580702874 ops=500363 p=12 *)
Lemma bsim_238_02 : halts (TM_from_str "1RB---_1RC0LA_1RD1LF_1LE0RD_0RG0RC_0LG0LB_1LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.
