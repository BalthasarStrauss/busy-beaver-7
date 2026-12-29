(* BSIM7_11615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152855757275425 ops=40403568 p=12 *)
Lemma bsim_11615_00 : halts (TM_from_str "1RB0RG_1LC1RD_1RF0RD_1RC0LE_1LD0LE_1LD0RA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40403584). vm_cast_no_check (eq_refl (Some true)). Qed.
