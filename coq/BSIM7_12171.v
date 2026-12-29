(* BSIM7_12171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2694024852477 ops=31931509 p=7 *)
Lemma bsim_12171_00 : halts (TM_from_str "1RB0RF_1RC0RG_0RD0LC_1LE1RA_1LC1LC_1RE1RD_---0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31931525). vm_cast_no_check (eq_refl (Some true)). Qed.
