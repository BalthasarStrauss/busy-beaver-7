(* BSIM7_320.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528697875794 ops=30254025 p=12 *)
Lemma bsim_320_00 : halts (TM_from_str "1RB0LC_1LC0RB_0RG1LD_1LE---_0LF0LD_1LA0RG_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254041). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=104241245306701 ops=39780692 p=12 *)
Lemma bsim_320_01 : halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LB1LF_0RE1RA_0LG---_0LB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39780708). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=356047568932097 ops=64310612 p=12 *)
Lemma bsim_320_02 : halts (TM_from_str "1RB1LC_0RC0LA_1RD1LE_1LD0RE_0RD1LF_1LA0RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64310628). vm_cast_no_check (eq_refl (Some true)). Qed.
