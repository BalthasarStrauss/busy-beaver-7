(* BSIM7_4013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33523228838638 ops=20383526 p=12 *)
Lemma bsim_4013_00 : halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_1LC1LB_1RF1RG_0RC1RF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20383542). vm_cast_no_check (eq_refl (Some true)). Qed.
