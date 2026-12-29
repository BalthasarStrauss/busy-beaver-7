(* BSIM7_4005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46040199629 ops=38220901 p=12 *)
Lemma bsim_4005_00 : halts (TM_from_str "1RB0LB_1RC1LB_1LD1RG_---0LE_0RC0LF_1LA1RF_0RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38220917). vm_cast_no_check (eq_refl (Some true)). Qed.
