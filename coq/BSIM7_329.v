(* BSIM7_329.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39921231359 ops=21211789 p=12 *)
Lemma bsim_329_00 : halts (TM_from_str "1RB1RE_0LC1RA_---1LD_0LE0LA_0RF1LG_1RB1RE_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211805). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=349319740065 ops=25079357 p=12 *)
Lemma bsim_329_01 : halts (TM_from_str "1RB1RE_1LC0RC_0RA0LD_1LC0LD_1RF0RG_0LF1RC_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25079373). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31923329130874 ops=33065193 p=12 *)
Lemma bsim_329_02 : halts (TM_from_str "1RB1RA_1RC1RF_1LD0RG_---1RE_1LF1LE_0LA0LC_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
