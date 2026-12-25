(* BSIM7_1467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90357276125914 ops=23772416 p=10 *)
Lemma bsim_1467_00 : halts (TM_from_str "1RB1RE_1RC1RG_1LD1RA_0LG0LA_0RF---_0RB0RC_0LF1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23772432). vm_cast_no_check (eq_refl (Some true)). Qed.
