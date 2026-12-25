(* BSIM7_640.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9790473076009 ops=23464731 p=8 *)
Lemma bsim_640_00 : halts (TM_from_str "1RB1LC_1LC1RG_0RE1LD_0LC1RA_1RF1LE_---0RA_1RC0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23464747). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42668942388 ops=23519284 p=12 *)
Lemma bsim_640_01 : halts (TM_from_str "1RB1RC_1LC0RA_---1RD_1RE1LD_1LD1RF_0LC0LG_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23519300). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=56884151345 ops=23519286 p=12 *)
Lemma bsim_640_02 : halts (TM_from_str "1RB1LF_1RC1RD_1LD0RB_1RE1LD_---1RF_0RG0LA_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23519302). vm_cast_no_check (eq_refl (Some true)). Qed.
