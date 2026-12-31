(* BSIM7_18071.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18071) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25975826499354 ops=20407699 p=12 *)
Lemma bsim_18071_00 : halts (TM_from_str "1RB1RA_0LC0LG_1LD0RC_1LE---_0LF1LE_1RA1LB_0LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20407715). vm_cast_no_check (eq_refl (Some true)). Qed.
