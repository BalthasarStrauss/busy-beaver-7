(* BSIM7_282.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173353530275839 ops=23356986 p=11 *)
Lemma bsim_282_00 : halts (TM_from_str "1RB0LF_0RC---_1RD1LC_1RE1LF_0LA1RA_0RG1RF_1LE0RE") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 23357002). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=59870147566746 ops=28234158 p=9 *)
Lemma bsim_282_01 : halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LA0LE_0RE1LF_1LD0LC_1LA0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28234174). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44101560373143 ops=30679357 p=12 *)
Lemma bsim_282_02 : halts (TM_from_str "1RB0LF_1RC0RA_0RD0RG_1LE---_1LA1LE_0RE0LE_0RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30679373). vm_cast_no_check (eq_refl (Some true)). Qed.
