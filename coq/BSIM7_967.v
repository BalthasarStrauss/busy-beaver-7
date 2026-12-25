(* BSIM7_967.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34421237163841 ops=26604920 p=8 *)
Lemma bsim_967_00 : halts (TM_from_str "1RB0LF_1RC0RE_1RD0RG_1LE0LD_0RF1LD_0RA1RF_---0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26604936). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63529942753737 ops=26639358 p=12 *)
Lemma bsim_967_01 : halts (TM_from_str "1RB0LE_1RC0RA_0RD1RF_1RE0LB_1LA0LE_1RG---_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26639374). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48414932157363 ops=26700666 p=12 *)
Lemma bsim_967_02 : halts (TM_from_str "1RB1LC_0RC1RF_1LD1RG_0LE1LC_1LA0RA_0RB0RF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26700682). vm_cast_no_check (eq_refl (Some true)). Qed.
