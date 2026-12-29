(* BSIM7_14405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21479000261059 ops=20529749 p=10 *)
Lemma bsim_14405_00 : halts (TM_from_str "1RB---_1RC1LF_1RD1RC_0RE1RG_1LF1RA_0LB0LF_0RC0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20529765). vm_cast_no_check (eq_refl (Some true)). Qed.
