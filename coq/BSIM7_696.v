(* BSIM7_696.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 696) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50699017119974 ops=31642380 p=10 *)
Lemma bsim_696_00 : halts (TM_from_str "1RB1RA_0RC1RC_1LD0RG_1LE---_0RA1LF_1LE0LF_1LE1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31642396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47508931662417 ops=31682850 p=10 *)
Lemma bsim_696_01 : halts (TM_from_str "1RB1LF_1RC0RD_0LD0RF_1RG1RE_1LA1RB_1LA0LA_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31682866). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=112817728392517 ops=31765828 p=12 *)
Lemma bsim_696_02 : halts (TM_from_str "1RB0RD_0RC1RG_1LD1LC_0LE1RA_---1LF_1RD0LF_1RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31765844). vm_cast_no_check (eq_refl (Some true)). Qed.
