(* BSIM7_281.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57912983880 ops=546174 p=12 *)
Lemma bsim_281_00 : halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE1RG_0LA0LB_0RC0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 546190). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57912983931 ops=546175 p=12 *)
Lemma bsim_281_01 : halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE1LG_0LA0LB_0RC0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 546191). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23916795541 ops=550600 p=12 *)
Lemma bsim_281_02 : halts (TM_from_str "1RB1LF_1RC1LG_1LD0RC_1LE0LC_0LA---_1LA0LF_1LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 550616). vm_cast_no_check (eq_refl (Some true)). Qed.
