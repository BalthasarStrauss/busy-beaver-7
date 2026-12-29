(* BSIM7_11548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131906205248634 ops=29063089 p=12 *)
Lemma bsim_11548_00 : halts (TM_from_str "1RB0LF_1RC1RF_0LC1RD_0RE---_0RF1RG_1LA0LA_0RF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29063105). vm_cast_no_check (eq_refl (Some true)). Qed.
