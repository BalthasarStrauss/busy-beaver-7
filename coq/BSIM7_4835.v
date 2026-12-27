(* BSIM7_4835.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33648342641 ops=30184946 p=3 *)
Lemma bsim_4835_00 : halts (TM_from_str "1RB---_1LC1LG_1RE0RD_1LB0LD_0RA1RF_1RG1RC_1LC0RF") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184962). vm_cast_no_check (eq_refl (Some true)). Qed.
