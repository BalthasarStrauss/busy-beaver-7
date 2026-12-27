(* BSIM7_6545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42453438991621 ops=27882065 p=12 *)
Lemma bsim_6545_00 : halts (TM_from_str "1RB0RB_1LC0RA_0RE1LD_0LE0LG_1RA1LF_0LC1LB_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27882081). vm_cast_no_check (eq_refl (Some true)). Qed.
