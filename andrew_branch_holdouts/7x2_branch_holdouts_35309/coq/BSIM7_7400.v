(* BSIM7_7400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16937628040 ops=307327115 p=12 *)
Lemma bsim_7400_00 : halts (TM_from_str "1RB0LA_1RC1RG_0RD1RF_1LE0RF_1LA0RG_1LE1RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 307327131). vm_cast_no_check (eq_refl (Some true)). Qed.
