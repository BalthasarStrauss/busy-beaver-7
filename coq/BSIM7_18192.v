(* BSIM7_18192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35299947254 ops=21867040 p=12 *)
Lemma bsim_18192_00 : halts (TM_from_str "1RB1LD_1RC1LG_0RD0RB_1RE0RA_1LF0LB_---1LE_1RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21867056). vm_cast_no_check (eq_refl (Some true)). Qed.
