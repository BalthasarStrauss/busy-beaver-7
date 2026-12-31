(* BSIM7_16444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57287732809309 ops=21918767 p=12 *)
Lemma bsim_16444_00 : halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1RB_0RF0RD_1RG0RA_1RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21918783). vm_cast_no_check (eq_refl (Some true)). Qed.
