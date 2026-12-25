(* BSIM7_670.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25249945183385 ops=20443700 p=12 *)
Lemma bsim_670_00 : halts (TM_from_str "1RB1RE_0RC0LF_1RD1RG_1LE0LD_1RA1LD_0LE0RF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20443716). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158332706924108 ops=20513140 p=12 *)
Lemma bsim_670_01 : halts (TM_from_str "1RB---_1RC0RE_1LD0LB_1RE1RD_1LF1RB_1LG0LF_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20513156). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22213035788764 ops=20589546 p=10 *)
Lemma bsim_670_02 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RA_1LE1RF_0LA0LE_1RA---_0RA0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20589562). vm_cast_no_check (eq_refl (Some true)). Qed.
