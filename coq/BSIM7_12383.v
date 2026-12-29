(* BSIM7_12383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61600430178872 ops=37209545 p=12 *)
Lemma bsim_12383_00 : halts (TM_from_str "1RB1RA_0LC0RA_1LD1LC_1LA0LE_0LF1LB_1LG1LB_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37209561). vm_cast_no_check (eq_refl (Some true)). Qed.
