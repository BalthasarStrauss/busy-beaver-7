(* BSIM7_18400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67019677409752 ops=23166749 p=12 *)
Lemma bsim_18400_00 : halts (TM_from_str "1RB0LA_1LC0RG_1RE0LD_0LC1LA_0RF1RB_1LC---_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23166765). vm_cast_no_check (eq_refl (Some true)). Qed.
