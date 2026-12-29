(* BSIM7_6487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10442464908 ops=142501453 p=8 *)
Lemma bsim_6487_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD1LB_1RA0LE_1LC1RF_0LG0LF_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 142501469). vm_cast_no_check (eq_refl (Some true)). Qed.
