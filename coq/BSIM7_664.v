(* BSIM7_664.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74726435765 ops=32425220 p=12 *)
Lemma bsim_664_00 : halts (TM_from_str "1RB0LD_1LC1RB_---1LD_0LE1LG_1RE1LF_1RG0RB_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425236). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20757211055780 ops=32548124 p=12 *)
Lemma bsim_664_01 : halts (TM_from_str "1RB1LE_1RC0RF_0RD1RA_1LE1RA_0LA0LE_1RA0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32548140). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=67725446678 ops=32553979 p=6 *)
Lemma bsim_664_02 : halts (TM_from_str "1RB1RE_0LC0RA_1LE1RD_1RC1RF_0RD0LF_0RB1RG_0LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32553995). vm_cast_no_check (eq_refl (Some true)). Qed.
