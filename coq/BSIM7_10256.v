(* BSIM7_10256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965049573151 ops=43890277 p=12 *)
Lemma bsim_10256_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0LG1RC_1LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43890293). vm_cast_no_check (eq_refl (Some true)). Qed.
