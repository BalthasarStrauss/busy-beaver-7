(* BSIM7_334.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18392578305 ops=659675 p=12 *)
Lemma bsim_334_00 : halts (TM_from_str "1RB---_0RC0RB_1RD0LA_1LE1RB_0RF0LE_0LD1RG_1RF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 659691). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18393197250 ops=659675 p=12 *)
Lemma bsim_334_01 : halts (TM_from_str "1RB---_0RC0RB_1RD0LG_1LE1RB_0RF0LE_0LD1RG_1RF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 659691). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18393197250 ops=659675 p=12 *)
Lemma bsim_334_02 : halts (TM_from_str "1RB---_0RC0RB_1RD0LG_1LE1RB_0RF0LE_0LD1RG_1RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 659691). vm_cast_no_check (eq_refl (Some true)). Qed.
