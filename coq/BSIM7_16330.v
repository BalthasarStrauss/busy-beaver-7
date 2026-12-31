(* BSIM7_16330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50370077983664 ops=21400683 p=7 *)
Lemma bsim_16330_00 : halts (TM_from_str "1RB0RG_1RC1RE_0RD0LF_1RE0RA_1LC0RF_0LB0LC_1RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21400699). vm_cast_no_check (eq_refl (Some true)). Qed.
