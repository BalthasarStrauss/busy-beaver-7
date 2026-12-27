(* BSIM7_9388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=206769340153091 ops=42176320 p=12 *)
Lemma bsim_9388_00 : halts (TM_from_str "1RB1RG_1LC1RE_1RD0LC_0LB0RE_1RF1RA_0RD1RB_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42176336). vm_cast_no_check (eq_refl (Some true)). Qed.
