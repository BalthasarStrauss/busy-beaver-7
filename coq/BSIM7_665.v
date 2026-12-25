(* BSIM7_665.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 665) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25538668707740 ops=32743847 p=12 *)
Lemma bsim_665_00 : halts (TM_from_str "1RB0LC_1RC1RF_1LD1RC_1LA1LE_1LD0RA_1RG1RF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32743863). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25538638247546 ops=32927931 p=12 *)
Lemma bsim_665_01 : halts (TM_from_str "1RB1LE_1RC1RG_1RD1RB_1LE0RF_0LA0LD_1LD1RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32927947). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=53785473556528 ops=33021259 p=12 *)
Lemma bsim_665_02 : halts (TM_from_str "1RB---_1LC0LB_1LE1LD_1RE1LA_0LG0RF_0RD0RF_1RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33021275). vm_cast_no_check (eq_refl (Some true)). Qed.
