(* BSIM7_17847.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3336891401506 ops=24933615 p=8 *)
Lemma bsim_17847_00 : halts (TM_from_str "1RB0RB_1RC1RF_1LD0LE_1RA0LC_1LC1RG_0RG---_0RD0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24933631). vm_cast_no_check (eq_refl (Some true)). Qed.
