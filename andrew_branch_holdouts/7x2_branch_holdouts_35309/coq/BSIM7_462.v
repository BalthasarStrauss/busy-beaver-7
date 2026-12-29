(* BSIM7_462.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 462) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66778982929 ops=852595 p=12 *)
Lemma bsim_462_00 : halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1LE0RG_0LF1LB_1LG1RD_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 852611). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61204745157 ops=852760 p=4 *)
Lemma bsim_462_01 : halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE1RF_1RB1LB_1RA0LE_---1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 852776). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61386250659 ops=853983 p=4 *)
Lemma bsim_462_02 : halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE1RF_1RB1LB_1RA1LE_---1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 853999). vm_cast_no_check (eq_refl (Some true)). Qed.
