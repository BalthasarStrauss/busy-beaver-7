(* BSIM7_12113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39083939316 ops=23939670 p=6 *)
Lemma bsim_12113_00 : halts (TM_from_str "1RB1RE_1RC0RA_1LD1RB_0RE0LD_0LF1RG_1LD0LG_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23939686). vm_cast_no_check (eq_refl (Some true)). Qed.
