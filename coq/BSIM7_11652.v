(* BSIM7_11652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=217548950319 ops=46546568 p=12 *)
Lemma bsim_11652_00 : halts (TM_from_str "1RB0RB_1LB0LC_1RD1LE_0RB0RA_1RF1RG_---0RG_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546584). vm_cast_no_check (eq_refl (Some true)). Qed.
