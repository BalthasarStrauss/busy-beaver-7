(* BSIM7_513.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11885276111 ops=954142 p=9 *)
Lemma bsim_513_00 : halts (TM_from_str "1RB0RF_1LC1RE_0LE1LD_1LC0LD_1LF1LG_1RA0RF_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42091012081 ops=954590 p=12 *)
Lemma bsim_513_01 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE---_0LA1LE_1RE0LG_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 954606). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=84324039097 ops=963759 p=4 *)
Lemma bsim_513_02 : halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE1RF_1RB1LB_1RA1RD_---1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 963775). vm_cast_no_check (eq_refl (Some true)). Qed.
