(* BSIM7_11834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=188662779018 ops=29077365 p=10 *)
Lemma bsim_11834_00 : halts (TM_from_str "1RB0RG_1LC0RF_0LD0LB_0LE0LE_1RF1LE_0RA1RB_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29077381). vm_cast_no_check (eq_refl (Some true)). Qed.
