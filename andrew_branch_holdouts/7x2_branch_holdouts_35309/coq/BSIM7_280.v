(* BSIM7_280.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57912983885 ops=546174 p=12 *)
Lemma bsim_280_00 : halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE1RB_0LA0LB_0RC0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 546190). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57912983883 ops=546174 p=12 *)
Lemma bsim_280_01 : halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE1RD_0LA0LB_0RC0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 546190). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57912983885 ops=546174 p=12 *)
Lemma bsim_280_02 : halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE1RF_0LA0LB_0RC0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 546190). vm_cast_no_check (eq_refl (Some true)). Qed.
