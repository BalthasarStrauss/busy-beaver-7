(* BSIM7_3834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61787848409730 ops=26987862 p=12 *)
Lemma bsim_3834_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LE0LD_0LB1LF_1RB0RG_0RA---_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26987878). vm_cast_no_check (eq_refl (Some true)). Qed.
