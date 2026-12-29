(* BSIM7_4140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76727047509272 ops=44780298 p=12 *)
Lemma bsim_4140_00 : halts (TM_from_str "1RB0RB_0RC0LC_1LD1RA_0LE0LD_1RF1LD_0RG---_1RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44780314). vm_cast_no_check (eq_refl (Some true)). Qed.
