(* BSIM7_12114.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39083917820 ops=23939670 p=6 *)
Lemma bsim_12114_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB---_1LD1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23939686). vm_cast_no_check (eq_refl (Some true)). Qed.
