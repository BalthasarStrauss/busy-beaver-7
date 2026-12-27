(* BSIM7_3024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256592185853 ops=32969039 p=10 *)
Lemma bsim_3024_00 : halts (TM_from_str "1RB0LB_0RC1RB_1LD1RC_0LA0LE_0RA1LF_1LG0RC_---0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32969055). vm_cast_no_check (eq_refl (Some true)). Qed.
