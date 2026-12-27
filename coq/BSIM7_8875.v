(* BSIM7_8875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25037763551 ops=40881170 p=8 *)
Lemma bsim_8875_00 : halts (TM_from_str "1RB0RA_0LC0RE_1LD1RC_0RE0LB_1RA0RF_1LG0RG_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40881186). vm_cast_no_check (eq_refl (Some true)). Qed.
