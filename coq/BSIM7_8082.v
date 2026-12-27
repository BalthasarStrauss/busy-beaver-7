(* BSIM7_8082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26386073551457 ops=33589051 p=12 *)
Lemma bsim_8082_00 : halts (TM_from_str "1RB1LE_1RC1LB_0RD0RB_1RE0RF_1LA0LE_1RG1RD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33589067). vm_cast_no_check (eq_refl (Some true)). Qed.
