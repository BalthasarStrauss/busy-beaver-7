(* BSIM7_2645.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2645) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=77513617855 ops=34658111 p=12 *)
Lemma bsim_2645_00 : ~ halts (TM_from_str "1RB1RA_0RC1RG_0RD0RC_1LE0LE_1LD1LF_1RA1RC_---0RE") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 34658127). vm_cast_no_check (eq_refl (Some false)). Qed.
