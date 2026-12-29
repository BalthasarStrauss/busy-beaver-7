(* BSIM7_599.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 599) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20729561020 ops=1395594 p=8 *)
Lemma bsim_599_00 : halts (TM_from_str "1RB0LA_1RC0LC_0RD1RG_1LE1RA_0LF0RF_---1LA_0RA1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1395610). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20729561020 ops=1395594 p=8 *)
Lemma bsim_599_01 : halts (TM_from_str "1RB0LA_1RC0LC_0RD1RG_1LE1RA_0LF1RF_---1LA_0RA1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1395610). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102783401020 ops=1413990 p=12 *)
Lemma bsim_599_02 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RC_0LG---_0LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1414006). vm_cast_no_check (eq_refl (Some true)). Qed.
