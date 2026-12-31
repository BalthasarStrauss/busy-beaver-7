(* BSIM7_17638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23456390711901 ops=22019690 p=12 *)
Lemma bsim_17638_00 : halts (TM_from_str "1RB0LG_0RC1RF_0RD0RF_1LE---_0RF1RB_1RG0LE_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22019706). vm_cast_no_check (eq_refl (Some true)). Qed.
