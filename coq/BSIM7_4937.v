(* BSIM7_4937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145682714694 ops=29360278 p=12 *)
Lemma bsim_4937_00 : halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0LF0LA_1RC0RF_1RG0RD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29360294). vm_cast_no_check (eq_refl (Some true)). Qed.
