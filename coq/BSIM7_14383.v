(* BSIM7_14383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28333231475075 ops=25005976 p=12 *)
Lemma bsim_14383_00 : halts (TM_from_str "1RB0RC_1LC1LB_1RD0LB_1RG1RE_1RF0RC_0RD0RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25005992). vm_cast_no_check (eq_refl (Some true)). Qed.
