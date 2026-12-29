(* BSIM7_15088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72247187165 ops=26166416 p=12 *)
Lemma bsim_15088_00 : halts (TM_from_str "1RB0LF_1RC1LG_1LD1RG_1RE1LD_---1RA_0RB1LA_0LG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
