(* BSIM7_16340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8590869850707 ops=21430636 p=12 *)
Lemma bsim_16340_00 : halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_0LE0LC_1RF0LF_0RB0LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21430652). vm_cast_no_check (eq_refl (Some true)). Qed.
