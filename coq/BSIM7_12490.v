(* BSIM7_12490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42453438991607 ops=27882065 p=12 *)
Lemma bsim_12490_00 : halts (TM_from_str "1RB0RB_1LC0RA_0RE1LD_0LE1LG_1RA1LF_0LC1LB_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27882081). vm_cast_no_check (eq_refl (Some true)). Qed.
