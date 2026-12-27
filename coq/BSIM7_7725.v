(* BSIM7_7725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22905119615405 ops=29020665 p=12 *)
Lemma bsim_7725_00 : halts (TM_from_str "1RB0LA_0LC0LE_1RF1LD_1LA0RG_1RD1LC_0RE0RF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29020681). vm_cast_no_check (eq_refl (Some true)). Qed.
