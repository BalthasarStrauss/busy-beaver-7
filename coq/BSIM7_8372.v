(* BSIM7_8372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=210307005386077 ops=39364663 p=10 *)
Lemma bsim_8372_00 : halts (TM_from_str "1RB0LF_1LC0RG_0LC0LD_1RE1RC_1LF0RF_1RA1LD_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39364679). vm_cast_no_check (eq_refl (Some true)). Qed.
