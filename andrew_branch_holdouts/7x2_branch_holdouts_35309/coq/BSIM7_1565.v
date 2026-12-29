(* BSIM7_1565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=289779627265 ops=3045594 p=12 *)
Lemma bsim_1565_00 : halts (TM_from_str "1RB---_1RC1RA_1RD0RB_0RE0LE_1LF1RC_0LG0LF_1LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3045610). vm_cast_no_check (eq_refl (Some true)). Qed.
