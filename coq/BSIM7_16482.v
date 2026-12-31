(* BSIM7_16482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28900321328261 ops=21969609 p=12 *)
Lemma bsim_16482_00 : halts (TM_from_str "1RB1RC_1LC1LE_0RD0LB_1RE1RA_1LG1LF_1RD1LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21969625). vm_cast_no_check (eq_refl (Some true)). Qed.
