(* BSIM7_12053.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12053) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69250740976398 ops=35666304 p=12 *)
Lemma bsim_12053_00 : halts (TM_from_str "1RB0RD_1LB0RC_0RE1LD_1LC0LD_0RF1RE_1RA1RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666320). vm_cast_no_check (eq_refl (Some true)). Qed.
