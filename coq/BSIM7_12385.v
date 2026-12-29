(* BSIM7_12385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118518103200526 ops=37840463 p=10 *)
Lemma bsim_12385_00 : halts (TM_from_str "1RB0LD_1LC0RB_1RC1LD_1LC0LE_1RF1LG_1RB---_0LF0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37840479). vm_cast_no_check (eq_refl (Some true)). Qed.
