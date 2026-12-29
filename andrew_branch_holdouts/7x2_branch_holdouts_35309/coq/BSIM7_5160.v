(* BSIM7_5160.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5160) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31480351038 ops=84220089 p=4 *)
Lemma bsim_5160_00 : halts (TM_from_str "1RB1LG_0RC0RB_1RD0RA_0LE---_1LG0RF_1LD0LE_0LA0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 84220105). vm_cast_no_check (eq_refl (Some true)). Qed.
