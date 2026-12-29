(* BSIM7_6298.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=408484871387 ops=114990590 p=6 *)
Lemma bsim_6298_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA1RG_1RA1RC_0LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 114990606). vm_cast_no_check (eq_refl (Some true)). Qed.
