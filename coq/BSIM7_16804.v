(* BSIM7_16804.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16804) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20887485206510 ops=22362116 p=8 *)
Lemma bsim_16804_00 : halts (TM_from_str "1RB0RB_1RC1RG_0RD0LF_1LE0RC_0LF0LE_1RG1LE_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22362132). vm_cast_no_check (eq_refl (Some true)). Qed.
