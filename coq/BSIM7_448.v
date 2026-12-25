(* BSIM7_448.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22692705864497 ops=21449782 p=12 *)
Lemma bsim_448_00 : halts (TM_from_str "1RB1RG_1RC1RD_1LC0RB_0RE1RA_1RF0RF_0LA0LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21449798). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61572709876529 ops=22086644 p=12 *)
Lemma bsim_448_01 : halts (TM_from_str "1RB1RG_1RC0RA_1RD1RE_0LE1LF_1RA1LF_1LC0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086660). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76804311311 ops=23620760 p=12 *)
Lemma bsim_448_02 : halts (TM_from_str "1RB0RF_1RC0RD_1LD1RB_1RE1LE_0LG1RA_---1LG_1LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23620776). vm_cast_no_check (eq_refl (Some true)). Qed.
