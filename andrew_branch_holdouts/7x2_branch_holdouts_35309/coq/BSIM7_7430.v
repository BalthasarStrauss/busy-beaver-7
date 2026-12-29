(* BSIM7_7430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50169801912 ops=312139926 p=12 *)
Lemma bsim_7430_00 : halts (TM_from_str "1RB0RG_1RC0LE_1LD1RE_1RC1LD_1LF0RC_1RG0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 312139942). vm_cast_no_check (eq_refl (Some true)). Qed.
