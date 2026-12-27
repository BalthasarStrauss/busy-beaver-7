(* BSIM7_8055.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8055) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177383843058 ops=29674852 p=12 *)
Lemma bsim_8055_00 : halts (TM_from_str "1RB0RF_1LC0RC_0LD1LC_1RA1LE_0RC1LF_0RG0LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29674868). vm_cast_no_check (eq_refl (Some true)). Qed.
