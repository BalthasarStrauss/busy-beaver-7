(* BSIM7_888.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116448663714707 ops=31539074 p=12 *)
Lemma bsim_888_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_0LF0LG_0LC1LB_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31539090). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=109592829336270 ops=31815762 p=12 *)
Lemma bsim_888_01 : halts (TM_from_str "1RB0LB_0RC0LE_1LD1LF_1RE1LA_---0LF_0RG1RF_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31815778). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65629594345 ops=31954662 p=12 *)
Lemma bsim_888_02 : halts (TM_from_str "1RB1RF_1RC1RA_1LD1LE_0RB1LC_0LC1RF_---0RG_1RC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31954678). vm_cast_no_check (eq_refl (Some true)). Qed.
