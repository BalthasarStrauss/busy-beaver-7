(* BSIM7_12268.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12268) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49580332443177 ops=22930365 p=8 *)
Lemma bsim_12268_00 : halts (TM_from_str "1RB0RF_1RC1RG_1RD---_1LE1LF_0LB1LE_0RG1RA_0LE0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22930381). vm_cast_no_check (eq_refl (Some true)). Qed.
