(* BSIM7_1963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74403970597 ops=28309668 p=12 *)
Lemma bsim_1963_00 : halts (TM_from_str "1RB0RD_1LC0LG_0LD1LB_1RE1LF_0RA1RC_0LD1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28309684). vm_cast_no_check (eq_refl (Some true)). Qed.
