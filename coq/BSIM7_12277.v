(* BSIM7_12277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91431766529496 ops=23652431 p=12 *)
Lemma bsim_12277_00 : halts (TM_from_str "1RB0LG_1LC1RF_1LA1LD_1LE0LD_0LB0RB_1LC0RF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23652447). vm_cast_no_check (eq_refl (Some true)). Qed.
