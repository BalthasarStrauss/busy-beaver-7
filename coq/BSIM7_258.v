(* BSIM7_258.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37682495616430 ops=34102456 p=12 *)
Lemma bsim_258_00 : halts (TM_from_str "1RB1LE_0RC1RB_1RD1RG_1RE1LG_0LF0LE_1RA1LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34102472). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158122145611207 ops=41032899 p=10 *)
Lemma bsim_258_01 : halts (TM_from_str "1RB1RB_1RC0LF_1RD0RA_1LE0RG_1LB1LF_1LA1LE_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41032915). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=220676594012 ops=83423667 p=12 *)
Lemma bsim_258_02 : halts (TM_from_str "1RB0RC_1RC1RF_1LD1RC_1LB0LE_1RA1LE_1RE1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 83423683). vm_cast_no_check (eq_refl (Some true)). Qed.
