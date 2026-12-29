(* BSIM7_6380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26125723171 ops=115897325 p=2 *)
Lemma bsim_6380_00 : halts (TM_from_str "1RB0RF_1RC0RA_1LD0RB_0LE0LC_1RA0LC_0RG---_1RF0RA") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 115897341). vm_cast_no_check (eq_refl (Some true)). Qed.
