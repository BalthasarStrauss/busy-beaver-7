(* BSIM7_16018.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16018) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2828609544048 ops=25865795 p=8 *)
Lemma bsim_16018_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD0LB_1RA0LG_1LB0RF_1RE0RF_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25865811). vm_cast_no_check (eq_refl (Some true)). Qed.
