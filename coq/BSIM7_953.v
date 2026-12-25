(* BSIM7_953.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8702602992914 ops=21631674 p=8 *)
Lemma bsim_953_00 : halts (TM_from_str "1RB0LD_1LC1RB_0LA0RD_0RB1RE_1LA1RF_1RG0RE_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21631690). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16126079306832 ops=21873919 p=9 *)
Lemma bsim_953_01 : halts (TM_from_str "1RB1LG_0LC---_0LD0LC_1RE0LG_0RF1RD_1LF0RD_1LC1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21873935). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=56818813538 ops=22012461 p=12 *)
Lemma bsim_953_02 : halts (TM_from_str "1RB---_1LC0LF_0LE0RD_1RF1RC_1LA0RF_1LB1RG_1RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22012477). vm_cast_no_check (eq_refl (Some true)). Qed.
