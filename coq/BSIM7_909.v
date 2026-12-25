(* BSIM7_909.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 909) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17430952794192 ops=20208327 p=12 *)
Lemma bsim_909_00 : halts (TM_from_str "1RB1LC_0LC0LE_0RA0RD_1RE1RG_1LB1LF_0LB0RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20208343). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42705554605830 ops=20234626 p=12 *)
Lemma bsim_909_01 : halts (TM_from_str "1RB1RC_1LC1RC_1RE0LD_1LC0LD_0RG1RF_0RA---_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20234642). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=104790807215805 ops=20306528 p=12 *)
Lemma bsim_909_02 : halts (TM_from_str "1RB1RA_0RC1RD_0LD1RC_1LE0RF_1RF0LE_1RG---_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
