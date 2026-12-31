(* BSIM7_18730.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54186660218996 ops=24479227 p=12 *)
Lemma bsim_18730_00 : halts (TM_from_str "1RB0RA_1RC1LF_1RD0LC_1LD0LE_0RA1LB_1LC1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24479243). vm_cast_no_check (eq_refl (Some true)). Qed.
