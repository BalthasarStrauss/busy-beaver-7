(* BSIM7_930.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=191689169505 ops=26067250 p=6 *)
Lemma bsim_930_00 : halts (TM_from_str "1RB0RA_0LC0RB_1LE0RD_1LB1LG_1LF0RF_1RA1LD_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26067266). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=59015562623 ops=26358950 p=12 *)
Lemma bsim_930_01 : halts (TM_from_str "1RB1LB_0LC0RA_---1LD_1RE0LG_0LF1RD_0LA1LF_1LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26358966). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=135152763832512 ops=26544867 p=12 *)
Lemma bsim_930_02 : halts (TM_from_str "1RB1LD_1RC0LB_1LA---_1RF0RE_1RA1LC_1LB0RG_0RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26544883). vm_cast_no_check (eq_refl (Some true)). Qed.
