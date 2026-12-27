(* BSIM7_8624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108612163345901 ops=33751699 p=12 *)
Lemma bsim_8624_00 : halts (TM_from_str "1RB1LB_0RC1RB_1RD0LF_0RE1RA_1LF1RG_1LC0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33751715). vm_cast_no_check (eq_refl (Some true)). Qed.
