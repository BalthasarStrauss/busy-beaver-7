(* BSIM7_625.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=287420216309 ops=71242420 p=12 *)
Lemma bsim_625_00 : halts (TM_from_str "1RB0LB_1LC0LE_---0LD_1LA1LF_0RA1RA_1LD0RG_1RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71242436). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=287420230843 ops=71245219 p=12 *)
Lemma bsim_625_01 : halts (TM_from_str "1RB0LG_1RC1RA_1LD0RD_1RF0RE_0LC1LC_---0RB_1LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71245235). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=185720430298 ops=71331100 p=12 *)
Lemma bsim_625_02 : halts (TM_from_str "1RB1LF_1RC0RA_1LD1RB_0RF0LE_0LG1LC_0LA1RB_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71331116). vm_cast_no_check (eq_refl (Some true)). Qed.
