(* BSIM7_10474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65987632356091 ops=44685000 p=12 *)
Lemma bsim_10474_00 : halts (TM_from_str "1RB---_0LC1LE_1LD1LB_0RE1LA_1LC1RF_1LD0RG_1RE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44685016). vm_cast_no_check (eq_refl (Some true)). Qed.
