(* BSIM7_4670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86095129044091 ops=25643587 p=12 *)
Lemma bsim_4670_00 : halts (TM_from_str "1RB0RC_1RC1LB_1LD1RA_1LE1LA_---1LF_0LG0LC_1RB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25643603). vm_cast_no_check (eq_refl (Some true)). Qed.
