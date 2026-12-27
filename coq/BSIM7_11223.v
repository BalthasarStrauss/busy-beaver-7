(* BSIM7_11223.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11223) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107444634997 ops=46604899 p=12 *)
Lemma bsim_11223_00 : halts (TM_from_str "1RB0RG_1RC---_0RD0LE_1RE0LA_1LF1LC_0RA1LF_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46604915). vm_cast_no_check (eq_refl (Some true)). Qed.
