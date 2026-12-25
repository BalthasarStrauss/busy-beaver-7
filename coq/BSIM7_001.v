(* BSIM7_001.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127245967292193 ops=20306528 p=12 *)
Lemma bsim_001_00 : halts (TM_from_str "1RB---_1RC0LG_0RD1RE_0LE1RD_1LF0RA_1RG0LF_0LG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=142216094803687 ops=20306528 p=12 *)
Lemma bsim_001_01 : halts (TM_from_str "1RB1RE_0LC1LD_0RD1LC_1RG0LE_1LF1LG_1LB1LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24399978565999 ops=20420379 p=12 *)
Lemma bsim_001_02 : halts (TM_from_str "1RB1RC_1LC1RG_1RE0LD_1LC0LD_0RF0LA_0RA1RF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20420395). vm_cast_no_check (eq_refl (Some true)). Qed.
