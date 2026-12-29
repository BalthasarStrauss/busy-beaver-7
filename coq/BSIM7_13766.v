(* BSIM7_13766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46714283664935 ops=21549352 p=12 *)
Lemma bsim_13766_00 : halts (TM_from_str "1RB1RC_0RC1RG_0LD0LE_1LD0LA_1RF1LF_0RB0LC_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21549368). vm_cast_no_check (eq_refl (Some true)). Qed.
