(* BSIM7_8270.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25783462461 ops=38793796 p=11 *)
Lemma bsim_8270_00 : halts (TM_from_str "1RB1LA_1LC1RF_0RD0LB_1LB1LE_1RA---_0LD0RG_1RC1RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 38793812). vm_cast_no_check (eq_refl (Some true)). Qed.
