(* BSIM7_3282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26434690823 ops=28718779 p=9 *)
Lemma bsim_3282_00 : halts (TM_from_str "1RB0LC_1RC0RG_0RD1LC_1LE1LF_1LF---_1LA1RF_1LD0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28718795). vm_cast_no_check (eq_refl (Some true)). Qed.
