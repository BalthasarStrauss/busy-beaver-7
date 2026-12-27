(* BSIM7_8489.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228151253447 ops=40120952 p=12 *)
Lemma bsim_8489_00 : halts (TM_from_str "1RB0RG_1RC1LE_0LD0RA_0LA1LB_0LB1LF_1LD---_1LF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40120968). vm_cast_no_check (eq_refl (Some true)). Qed.
