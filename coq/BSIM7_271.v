(* BSIM7_271.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140658839 ops=86371171 p=12 *)
Lemma bsim_271_00 : halts (TM_from_str "1RB0RF_1LC1LF_1LD1RC_1RE1LD_0RA0RB_1LG1RF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86371187). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1144097474290121 ops=95802420 p=12 *)
Lemma bsim_271_01 : halts (TM_from_str "1RB0LC_0RC0RG_1LD0LE_0LA1LF_0RA---_1LA1LE_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 95802436). vm_cast_no_check (eq_refl (Some true)). Qed.
