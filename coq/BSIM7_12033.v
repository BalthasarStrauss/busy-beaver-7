(* BSIM7_12033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160669303759367 ops=32485429 p=12 *)
Lemma bsim_12033_00 : halts (TM_from_str "1RB0RC_1LA0RD_1RE1LD_0LC0LD_1RA0RF_1RB0RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32485445). vm_cast_no_check (eq_refl (Some true)). Qed.
