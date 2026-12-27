(* BSIM7_8289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737622578834 ops=38966627 p=10 *)
Lemma bsim_8289_00 : halts (TM_from_str "1RB0LC_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA0RG_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38966643). vm_cast_no_check (eq_refl (Some true)). Qed.
