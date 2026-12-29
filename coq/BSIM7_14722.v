(* BSIM7_14722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31964926536 ops=25711333 p=6 *)
Lemma bsim_14722_00 : halts (TM_from_str "1RB0RG_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RA---_1RA1RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25711349). vm_cast_no_check (eq_refl (Some true)). Qed.
