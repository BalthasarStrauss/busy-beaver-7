(* BSIM7_18711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42218702406347 ops=24352460 p=12 *)
Lemma bsim_18711_00 : halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LE1LC_0LF1LG_0RA---_0LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24352476). vm_cast_no_check (eq_refl (Some true)). Qed.
