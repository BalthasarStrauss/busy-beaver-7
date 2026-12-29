(* BSIM7_7827.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7827) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3543439466395 ops=484869300 p=6 *)
Lemma bsim_7827_00 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB0RG_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 484869316). vm_cast_no_check (eq_refl (Some true)). Qed.
