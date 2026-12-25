(* BSIM7_307.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116776225408 ops=65854273 p=12 *)
Lemma bsim_307_00 : halts (TM_from_str "1RB1LE_0LC1RB_1LA0RD_1RC0RD_0LF---_1RG1LB_0LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65854289). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=230674411608672 ops=66860720 p=12 *)
Lemma bsim_307_01 : halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1RE1LD_1LB0RF_1LB1RG_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66860736). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=318085476076572 ops=67410015 p=12 *)
Lemma bsim_307_02 : halts (TM_from_str "1RB1RF_1RC0LF_1LD0RG_0RA0LE_1LA1LE_1LD1RD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67410031). vm_cast_no_check (eq_refl (Some true)). Qed.
