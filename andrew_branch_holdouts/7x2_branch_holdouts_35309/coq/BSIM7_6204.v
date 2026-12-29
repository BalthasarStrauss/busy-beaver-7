(* BSIM7_6204.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123346078313714 ops=100053231 p=12 *)
Lemma bsim_6204_00 : halts (TM_from_str "1RB1RG_1RC0RF_1LD0LC_1RE0LC_0RB0LB_1RD0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 100053247). vm_cast_no_check (eq_refl (Some true)). Qed.
