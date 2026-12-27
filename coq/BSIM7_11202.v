(* BSIM7_11202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145047027353 ops=46546609 p=12 *)
Lemma bsim_11202_00 : halts (TM_from_str "1RB0RF_1RC1LC_0RD1RA_1LD0LE_1RC1LE_1RG0RD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546625). vm_cast_no_check (eq_refl (Some true)). Qed.
