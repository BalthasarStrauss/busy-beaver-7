(* BSIM7_13432.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13432) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13027923417881 ops=36939947 p=12 *)
Lemma bsim_13432_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1LA0LE_0LC1LF_0LG0LB_1LB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36939963). vm_cast_no_check (eq_refl (Some true)). Qed.
