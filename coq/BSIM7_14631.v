(* BSIM7_14631.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14631) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20225739892471 ops=25531680 p=12 *)
Lemma bsim_14631_00 : halts (TM_from_str "1RB0RD_1RC1RG_0LD1LC_1RF1LE_0RA0LF_1RA0LC_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25531696). vm_cast_no_check (eq_refl (Some true)). Qed.
