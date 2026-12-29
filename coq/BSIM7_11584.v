(* BSIM7_11584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66695520933 ops=33528148 p=12 *)
Lemma bsim_11584_00 : halts (TM_from_str "1RB---_1LC1RG_1LB0RD_0LF0LE_1LD1RC_1RG0LA_1RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33528164). vm_cast_no_check (eq_refl (Some true)). Qed.
