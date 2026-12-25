(* BSIM7_550.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=52565677646 ops=32970511 p=12 *)
Lemma bsim_550_00 : ~ halts (TM_from_str "1RB1RE_1LC1RA_1RD1LC_1RG0RB_1RA0LF_1LD1LE_---1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 32970527). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=64422483615 ops=32984828 p=12 *)
Lemma bsim_550_01 : halts (TM_from_str "1RB0LE_1LC1RA_1RG1LD_1RE1LC_1LF1LA_0RD1RF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32984844). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66712087721 ops=33528148 p=12 *)
Lemma bsim_550_02 : halts (TM_from_str "1RB---_1LC1RG_1LB0RD_0LF0LE_1LD1RC_1RA0LA_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33528164). vm_cast_no_check (eq_refl (Some true)). Qed.
