(* BSIM7_1475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=292582263333 ops=2641065 p=12 *)
Lemma bsim_1475_00 : halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0LD_0RB0RF_---0LC_0RE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2641081). vm_cast_no_check (eq_refl (Some true)). Qed.
