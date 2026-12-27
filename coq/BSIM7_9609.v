(* BSIM7_9609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907561948972 ops=24333864 p=4 *)
Lemma bsim_9609_00 : halts (TM_from_str "1RB1LG_1LC0RF_1LE0RD_1LC1RC_1LA0LF_1LB1RD_1RB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24333880). vm_cast_no_check (eq_refl (Some true)). Qed.
