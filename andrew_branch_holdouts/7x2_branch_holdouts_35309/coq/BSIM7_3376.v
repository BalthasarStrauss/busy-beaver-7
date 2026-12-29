(* BSIM7_3376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87013705604062 ops=30199602 p=12 *)
Lemma bsim_3376_00 : halts (TM_from_str "1RB1RD_1LC1LE_1RF0LD_1LA0LF_---1LC_0LG0RF_0RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30199618). vm_cast_no_check (eq_refl (Some true)). Qed.
