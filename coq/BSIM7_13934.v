(* BSIM7_13934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=477957873069 ops=23049268 p=6 *)
Lemma bsim_13934_00 : halts (TM_from_str "1RB1RA_1LC0RA_1RF1LD_1LE1RG_1RE0LF_1LG1LB_---0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23049284). vm_cast_no_check (eq_refl (Some true)). Qed.
