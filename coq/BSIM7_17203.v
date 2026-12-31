(* BSIM7_17203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34935913052989 ops=24037842 p=12 *)
Lemma bsim_17203_00 : halts (TM_from_str "1RB1LG_1LC1LE_0RE0LD_0LB0LB_1LA1RF_1LB0RF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24037858). vm_cast_no_check (eq_refl (Some true)). Qed.
