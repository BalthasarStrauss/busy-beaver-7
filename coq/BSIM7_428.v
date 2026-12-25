(* BSIM7_428.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128512335849069 ops=42998475 p=12 *)
Lemma bsim_428_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RB0LF_0LB0LG_1LE---_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42998491). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=340585921700519 ops=56945951 p=12 *)
Lemma bsim_428_01 : halts (TM_from_str "1RB1RF_1RC0RA_0RD1RG_1RE0RD_1LA0LE_0RB1LE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56945967). vm_cast_no_check (eq_refl (Some true)). Qed.
