(* BSIM7_16423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27885411755084 ops=21797086 p=10 *)
Lemma bsim_16423_00 : halts (TM_from_str "1RB1LE_1LC0RB_1LD0LC_1RA1RB_---1LF_0LD1LG_1LA1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21797102). vm_cast_no_check (eq_refl (Some true)). Qed.
