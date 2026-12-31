(* BSIM7_17304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100930867545 ops=20304425 p=12 *)
Lemma bsim_17304_00 : halts (TM_from_str "1RB0LF_0LB1LC_1RD0LE_0RE1RC_0LA0RF_1LE0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20304441). vm_cast_no_check (eq_refl (Some true)). Qed.
