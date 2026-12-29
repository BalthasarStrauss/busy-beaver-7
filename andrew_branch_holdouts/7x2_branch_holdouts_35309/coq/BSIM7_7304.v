(* BSIM7_7304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67006097875 ops=275267732 p=6 *)
Lemma bsim_7304_00 : halts (TM_from_str "1RB1RD_1RC0LE_0RD0RG_1RE0RG_1LB1RF_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 275267748). vm_cast_no_check (eq_refl (Some true)). Qed.
