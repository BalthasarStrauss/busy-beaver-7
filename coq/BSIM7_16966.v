(* BSIM7_16966.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32339994385856 ops=23453880 p=12 *)
Lemma bsim_16966_00 : halts (TM_from_str "1RB0LF_1LC0RG_0RD0LB_---1RE_1RF1RC_1LA1LF_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23453896). vm_cast_no_check (eq_refl (Some true)). Qed.
