(* BSIM7_461.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35562858940 ops=851391 p=12 *)
Lemma bsim_461_00 : halts (TM_from_str "1RB---_1LC1LE_1RD0LD_1LB1RB_0LG1RF_0RD0RF_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 851407). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66778982929 ops=852595 p=12 *)
Lemma bsim_461_01 : halts (TM_from_str "1RB---_1LC0RA_0LD0LC_1LE0RG_0LF1LB_1LG1RD_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 852611). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66778982931 ops=852595 p=12 *)
Lemma bsim_461_02 : halts (TM_from_str "1RB---_1LC1LA_0LD0LC_1LE0RG_0LF1LB_1LG1RD_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 852611). vm_cast_no_check (eq_refl (Some true)). Qed.
