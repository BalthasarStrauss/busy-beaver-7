(* BSIM7_14878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67071154288 ops=24085077 p=12 *)
Lemma bsim_14878_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LD1LB_1LE0LF_1RF0RD_1LG0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24085093). vm_cast_no_check (eq_refl (Some true)). Qed.
