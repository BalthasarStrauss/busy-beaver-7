(* BSIM7_540.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59243195290 ops=28517108 p=12 *)
Lemma bsim_540_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RB1RD_1RC0LE_1LF1LD_1LC0RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28517124). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=121089370751 ops=29032490 p=12 *)
Lemma bsim_540_01 : halts (TM_from_str "1RB1RE_0LC1RG_0LD1LC_1LE1LF_1RA0RD_0LG---_0RB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29032506). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61071816199 ops=29825407 p=12 *)
Lemma bsim_540_02 : halts (TM_from_str "1RB0RC_1LC1RG_1LD1LB_1RE0LB_0RB1RF_---1RE_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29825423). vm_cast_no_check (eq_refl (Some true)). Qed.
