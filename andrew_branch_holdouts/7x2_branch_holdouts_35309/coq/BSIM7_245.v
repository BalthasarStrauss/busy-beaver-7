(* BSIM7_245.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13452506004 ops=504533 p=12 *)
Lemma bsim_245_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE1LG_1RF1LE_1LE0LC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 504549). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13452506040 ops=504533 p=12 *)
Lemma bsim_245_01 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE1LG_1RF1LE_1LE0LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 504549). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13452506160 ops=504534 p=12 *)
Lemma bsim_245_02 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE0LG_1RF1LE_1LE0LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 504550). vm_cast_no_check (eq_refl (Some true)). Qed.
