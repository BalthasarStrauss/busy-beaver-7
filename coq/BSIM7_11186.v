(* BSIM7_11186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145090209808 ops=46546568 p=12 *)
Lemma bsim_11186_00 : halts (TM_from_str "1RB0RD_1LB0LC_1RD1LC_0RB0LE_---1RF_1RF1RG_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546584). vm_cast_no_check (eq_refl (Some true)). Qed.
