(* BSIM7_1473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52101211398 ops=23939670 p=6 *)
Lemma bsim_1473_00 : halts (TM_from_str "1RB1RE_1RC0RA_1LD1RB_0RE0LD_1LF1RG_0RF0LC_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23939686). vm_cast_no_check (eq_refl (Some true)). Qed.
