(* BSIM7_18028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54995952724296 ops=20882822 p=12 *)
Lemma bsim_18028_00 : halts (TM_from_str "1RB1RD_1LC0RA_0LD1LC_1RA1LE_0LF0RC_---0LG_0RG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20882838). vm_cast_no_check (eq_refl (Some true)). Qed.
