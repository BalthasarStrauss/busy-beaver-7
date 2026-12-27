(* BSIM7_2931.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58508928291 ops=21974432 p=12 *)
Lemma bsim_2931_00 : halts (TM_from_str "1RB1RG_0LC1RC_1RE1LD_1LC0LA_---0RF_1RD1RF_0RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21974448). vm_cast_no_check (eq_refl (Some true)). Qed.
