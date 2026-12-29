(* BSIM7_14717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37681989343729 ops=25676166 p=8 *)
Lemma bsim_14717_00 : halts (TM_from_str "1RB0RB_1LC0RG_0LF1LD_0RD1LE_0LC---_1LA0LB_1RA0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25676182). vm_cast_no_check (eq_refl (Some true)). Qed.
