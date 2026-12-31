(* BSIM7_15594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1158126714098384 ops=26554238 p=12 *)
Lemma bsim_15594_00 : halts (TM_from_str "1RB0LB_1RC0RA_0RD---_1LE1RF_1LF0RC_0LE1RG_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26554254). vm_cast_no_check (eq_refl (Some true)). Qed.
