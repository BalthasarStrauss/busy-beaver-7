(* BSIM7_7963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3796512411008 ops=34917364 p=8 *)
Lemma bsim_7963_00 : halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_0LE---_1LB0RF_0RA0LG_1LG0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34917380). vm_cast_no_check (eq_refl (Some true)). Qed.
