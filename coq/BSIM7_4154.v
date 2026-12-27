(* BSIM7_4154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38246693591921 ops=21029928 p=8 *)
Lemma bsim_4154_00 : halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LB1LF_0RF0RB_0LB1LC_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21029944). vm_cast_no_check (eq_refl (Some true)). Qed.
