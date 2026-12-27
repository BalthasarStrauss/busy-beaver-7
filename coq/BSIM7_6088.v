(* BSIM7_6088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20648783694710 ops=21405448 p=12 *)
Lemma bsim_6088_00 : halts (TM_from_str "1RB1RC_1RC---_1RD0RF_1LE0LE_0LA1LD_0RG1RF_0RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21405464). vm_cast_no_check (eq_refl (Some true)). Qed.
