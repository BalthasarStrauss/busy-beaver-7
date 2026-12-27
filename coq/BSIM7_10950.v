(* BSIM7_10950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15769085408523 ops=46261990 p=8 *)
Lemma bsim_10950_00 : halts (TM_from_str "1RB0RC_1LC0RG_0LF1LD_0RE0LE_0LC1LC_1RG1LE_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46262006). vm_cast_no_check (eq_refl (Some true)). Qed.
