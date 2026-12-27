(* BSIM7_10865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186034354507529 ops=45675012 p=12 *)
Lemma bsim_10865_00 : halts (TM_from_str "1RB1RG_0RC1LC_1LD1LF_1LE---_1RF0LF_0LB0RA_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45675028). vm_cast_no_check (eq_refl (Some true)). Qed.
