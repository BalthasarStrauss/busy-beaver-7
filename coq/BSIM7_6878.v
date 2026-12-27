(* BSIM7_6878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49492674637100 ops=30713257 p=10 *)
Lemma bsim_6878_00 : halts (TM_from_str "1RB0LE_1LC0RD_---1LA_1RB1RD_0LD1LF_1LG1LB_0LE0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30713273). vm_cast_no_check (eq_refl (Some true)). Qed.
