(* BSIM7_11180.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145068617193 ops=46546568 p=12 *)
Lemma bsim_11180_00 : halts (TM_from_str "1RB0LF_1LB0LC_1RD1LC_0RB1RE_1RF0RA_0RD0RG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546584). vm_cast_no_check (eq_refl (Some true)). Qed.
