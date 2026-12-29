(* BSIM7_13723.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13723) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203486368040 ops=21255587 p=9 *)
Lemma bsim_13723_00 : halts (TM_from_str "1RB0LB_1RC1LD_1LB1RF_0RE1RA_0RB0LC_0RG---_0RE0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21255603). vm_cast_no_check (eq_refl (Some true)). Qed.
