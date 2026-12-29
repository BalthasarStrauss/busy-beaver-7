(* BSIM7_11774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35180901692 ops=21605812 p=8 *)
Lemma bsim_11774_00 : halts (TM_from_str "1RB0RA_1RC0RD_1LB0RE_0LE1LD_0RF1LD_0LC1RG_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21605828). vm_cast_no_check (eq_refl (Some true)). Qed.
