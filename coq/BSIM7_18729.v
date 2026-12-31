(* BSIM7_18729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54186660218996 ops=24479227 p=12 *)
Lemma bsim_18729_00 : halts (TM_from_str "1RB0RA_1RC1LF_1RD0LC_1LD0LE_0RA1LB_1LC0LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24479243). vm_cast_no_check (eq_refl (Some true)). Qed.
