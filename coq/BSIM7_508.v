(* BSIM7_508.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42668936257 ops=23030063 p=12 *)
Lemma bsim_508_00 : halts (TM_from_str "1RB0RG_1LC0RA_1RD1LC_0LG1RE_0RC0LF_1RA1LE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23030079). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33157040560 ops=23078633 p=12 *)
Lemma bsim_508_01 : halts (TM_from_str "1RB0LB_1LC1LB_1LD1RC_1RF1LE_---1LA_1LB0RG_1RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23078649). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36596231876 ops=23227616 p=12 *)
Lemma bsim_508_02 : halts (TM_from_str "1RB0LD_1LC0RF_1LA1RD_0RB1LE_---1RB_1RD1LG_0LF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227632). vm_cast_no_check (eq_refl (Some true)). Qed.
