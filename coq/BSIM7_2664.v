(* BSIM7_2664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42474595484 ops=34828243 p=12 *)
Lemma bsim_2664_00 : halts (TM_from_str "1RB1LC_0RC0RA_1RD0LA_1LE1RC_0RB1LF_0RD0LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34828259). vm_cast_no_check (eq_refl (Some true)). Qed.
