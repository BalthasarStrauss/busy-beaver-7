(* BSIM7_470.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219892085918761 ops=37342306 p=12 *)
Lemma bsim_470_00 : halts (TM_from_str "1RB0LA_1LC1RE_0LD0RD_1RA1LB_---1RF_0LC1RG_1LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37342322). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83695106405 ops=45660019 p=12 *)
Lemma bsim_470_01 : halts (TM_from_str "1RB0LB_1RC1LC_0LD1RF_---1LE_1LB0RA_1LB0RG_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45660035). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31089549454 ops=46734748 p=12 *)
Lemma bsim_470_02 : halts (TM_from_str "1RB0RF_1RC1RC_1RD1LE_1RE0RA_1LF1LD_1LC0RG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46734764). vm_cast_no_check (eq_refl (Some true)). Qed.
