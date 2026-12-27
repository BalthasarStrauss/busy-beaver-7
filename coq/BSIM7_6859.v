(* BSIM7_6859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20464259288461 ops=28337582 p=12 *)
Lemma bsim_6859_00 : halts (TM_from_str "1RB---_1RC1RF_1LD0RB_0LG1LE_1LC0RF_0RG0RC_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28337598). vm_cast_no_check (eq_refl (Some true)). Qed.
