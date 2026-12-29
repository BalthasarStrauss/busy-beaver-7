(* BSIM7_15415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39091921156 ops=23939670 p=6 *)
Lemma bsim_15415_00 : halts (TM_from_str "1RB1RF_1RC0RA_1LD1RB_0RE0LD_0LF1RE_1LD1RG_0RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23939686). vm_cast_no_check (eq_refl (Some true)). Qed.
