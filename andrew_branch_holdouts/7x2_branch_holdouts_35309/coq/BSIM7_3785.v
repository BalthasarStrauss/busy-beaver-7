(* BSIM7_3785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37414557257 ops=32458013 p=12 *)
Lemma bsim_3785_00 : halts (TM_from_str "1RB---_1LC1RF_1LD1RC_1LD0LE_1RB1LE_1RG0RC_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32458029). vm_cast_no_check (eq_refl (Some true)). Qed.
