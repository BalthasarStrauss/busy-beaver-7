(* BSIM7_469.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3968069212296 ops=28077187 p=12 *)
Lemma bsim_469_00 : halts (TM_from_str "1RB0LC_1LA0RC_1RD0LG_1RE0RC_1RF1RD_1RA---_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28077203). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29386481658237 ops=33681215 p=12 *)
Lemma bsim_469_01 : halts (TM_from_str "1RB1LB_1RC0LA_1RD1RD_1LA1RE_0RA0RF_1RG0LB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33681231). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=118747079641078 ops=35650403 p=12 *)
Lemma bsim_469_02 : halts (TM_from_str "1RB1LB_0LC0RB_1RD0LB_1LE0RF_0LG0LF_0RD1LC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35650419). vm_cast_no_check (eq_refl (Some true)). Qed.
