(* BSIM7_9816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72607979942548 ops=43037802 p=12 *)
Lemma bsim_9816_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LE1LD_1LC0LB_1LF1LE_0LG0LC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43037818). vm_cast_no_check (eq_refl (Some true)). Qed.
