(* BSIM7_4762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104519087913 ops=58399774 p=12 *)
Lemma bsim_4762_00 : halts (TM_from_str "1RB1RD_0LC---_1RA1LC_1RA0LE_1RF1LD_1RG0RC_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58399790). vm_cast_no_check (eq_refl (Some true)). Qed.
