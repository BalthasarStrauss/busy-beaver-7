(* BSIM7_8171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=320854678037311 ops=37770194 p=12 *)
Lemma bsim_8171_00 : halts (TM_from_str "1RB1RF_1LC0RD_0RE1LA_1RB1RC_0RB1RA_0RG0LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37770210). vm_cast_no_check (eq_refl (Some true)). Qed.
