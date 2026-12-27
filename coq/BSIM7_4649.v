(* BSIM7_4649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173353477453631 ops=22859248 p=9 *)
Lemma bsim_4649_00 : halts (TM_from_str "1RB0LG_0LC1LB_1RD0LD_0RE1LE_1LF0RB_1LG---_1RA1LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22859264). vm_cast_no_check (eq_refl (Some true)). Qed.
