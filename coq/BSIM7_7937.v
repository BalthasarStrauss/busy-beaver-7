(* BSIM7_7937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8107188515886 ops=34346996 p=8 *)
Lemma bsim_7937_00 : halts (TM_from_str "1RB1RF_0LC0LG_0RD1LB_1LE0RA_1LC0RG_---1RG_1RC1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34347012). vm_cast_no_check (eq_refl (Some true)). Qed.
