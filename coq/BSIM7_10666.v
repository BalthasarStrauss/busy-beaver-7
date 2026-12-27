(* BSIM7_10666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85788110413169 ops=37665215 p=12 *)
Lemma bsim_10666_00 : halts (TM_from_str "1RB0LB_1RC0RC_1RD0LB_1RE0RA_1LF1RG_1LC1LE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37665231). vm_cast_no_check (eq_refl (Some true)). Qed.
