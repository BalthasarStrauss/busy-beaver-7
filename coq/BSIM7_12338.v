(* BSIM7_12338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18294534210894 ops=30367779 p=12 *)
Lemma bsim_12338_00 : halts (TM_from_str "1RB0RF_1RC1RB_0RD1RG_1LE0LE_1LA1LD_---1LD_0RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30367795). vm_cast_no_check (eq_refl (Some true)). Qed.
