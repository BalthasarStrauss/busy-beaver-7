(* BSIM7_6907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12149409603 ops=229623617 p=12 *)
Lemma bsim_6907_00 : halts (TM_from_str "1RB---_1LC0LG_0RD0LC_0LB1RE_0RF1RA_1RC0RB_0RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 229623633). vm_cast_no_check (eq_refl (Some true)). Qed.
