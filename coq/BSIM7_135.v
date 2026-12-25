(* BSIM7_135.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=212105871165836 ops=46536289 p=12 *)
Lemma bsim_135_00 : halts (TM_from_str "1RB0RA_1LC1RF_0LD1LC_1LE0LG_1RA1LB_---1LA_0LA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46536305). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=601690385801972 ops=57710129 p=12 *)
Lemma bsim_135_01 : halts (TM_from_str "1RB0LE_0RC0RD_1LA1RF_1RC0RA_1LC1RB_1LF0LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57710145). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=234562389716018 ops=79224658 p=12 *)
Lemma bsim_135_02 : halts (TM_from_str "1RB---_1LC1LF_1RF0LD_1RE0LA_0LB1LE_1RE1RG_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79224674). vm_cast_no_check (eq_refl (Some true)). Qed.
