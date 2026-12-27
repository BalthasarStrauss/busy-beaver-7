(* BSIM7_10364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=249401664658 ops=44147612 p=12 *)
Lemma bsim_10364_00 : halts (TM_from_str "1RB0LF_1LC1RB_1RF1LD_1RE0LE_0LG0LA_0RB0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44147628). vm_cast_no_check (eq_refl (Some true)). Qed.
