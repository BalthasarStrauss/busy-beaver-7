(* BSIM7_12797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907566623442 ops=23539276 p=4 *)
Lemma bsim_12797_00 : halts (TM_from_str "1RB---_1LC0RF_1LE0RD_1LC1RC_1LG0LF_1LB1RB_1RD1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23539292). vm_cast_no_check (eq_refl (Some true)). Qed.
