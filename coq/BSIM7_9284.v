(* BSIM7_9284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7036220011075 ops=41655670 p=6 *)
Lemma bsim_9284_00 : halts (TM_from_str "1RB0RG_1RC1RF_1RD0RA_1LE---_1LA1LE_0LC1RB_0RA0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41655686). vm_cast_no_check (eq_refl (Some true)). Qed.
