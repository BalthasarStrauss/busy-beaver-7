(* BSIM7_16012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2534953237655 ops=25212469 p=12 *)
Lemma bsim_16012_00 : halts (TM_from_str "1RB---_0RC0RB_1RD0RF_1LE0LG_1RB0LF_0LD1RA_0RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25212485). vm_cast_no_check (eq_refl (Some true)). Qed.
