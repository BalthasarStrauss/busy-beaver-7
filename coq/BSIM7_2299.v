(* BSIM7_2299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59803876834 ops=32056753 p=6 *)
Lemma bsim_2299_00 : halts (TM_from_str "1RB0RE_1RC0RG_1LD1RB_0RE0LD_0LC1RF_0RG---_1RB0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32056769). vm_cast_no_check (eq_refl (Some true)). Qed.
