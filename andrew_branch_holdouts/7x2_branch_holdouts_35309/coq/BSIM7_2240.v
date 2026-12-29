(* BSIM7_2240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6715260731883 ops=11588582 p=12 *)
Lemma bsim_2240_00 : halts (TM_from_str "1RB0RE_1RC1RD_0LD0LC_1RE1LC_1RF0RD_0RG---_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11588598). vm_cast_no_check (eq_refl (Some true)). Qed.
