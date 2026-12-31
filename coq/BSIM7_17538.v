(* BSIM7_17538.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34524461834979 ops=21177294 p=12 *)
Lemma bsim_17538_00 : halts (TM_from_str "1RB0LE_1RC0RA_1RD1RF_1LA0RF_1LA0LE_0RE0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21177310). vm_cast_no_check (eq_refl (Some true)). Qed.
