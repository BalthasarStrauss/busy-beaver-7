(* BSIM7_512.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56928734698 ops=23548886 p=12 *)
Lemma bsim_512_00 : halts (TM_from_str "1RB1LG_1RC1RF_1LD0RB_0LE1LD_1RB1RG_---1RE_1LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23548902). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=56928740868 ops=23548886 p=12 *)
Lemma bsim_512_01 : halts (TM_from_str "1RB1RF_1RC1RE_1LD0RB_0LA1LD_---1RA_1LB0LG_0RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23548902). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51815889363 ops=23603164 p=12 *)
Lemma bsim_512_02 : halts (TM_from_str "1RB0RE_1LC1LE_1LC0LD_1RA1LD_1LF0RC_1RG1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23603180). vm_cast_no_check (eq_refl (Some true)). Qed.
