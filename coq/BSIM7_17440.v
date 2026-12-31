(* BSIM7_17440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24715269266388 ops=24451086 p=12 *)
Lemma bsim_17440_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LE1LD_1LC0LC_1LF1LE_1LG0LB_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24451102). vm_cast_no_check (eq_refl (Some true)). Qed.
