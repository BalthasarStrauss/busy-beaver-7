(* BSIM7_356.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50319898789 ops=20937387 p=12 *)
Lemma bsim_356_00 : halts (TM_from_str "1RB0RF_1LC1RD_1LF1LA_0RG1RE_1RF---_1RA0LB_0RF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20937403). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=2735043617415 ops=24948787 p=12 *)
Lemma bsim_356_01 : halts (TM_from_str "1RB1LD_0RC---_1RD1RE_1LE1RC_0LG0RF_1RB0RD_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24948803). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=341270718669764 ops=30767686 p=12 *)
Lemma bsim_356_02 : halts (TM_from_str "1RB0RD_0RC0RG_1RD0LC_1RE0RF_1LF1LC_1RA1LE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30767702). vm_cast_no_check (eq_refl (Some true)). Qed.
