(* BSIM7_2074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119153007289128 ops=29681938 p=12 *)
Lemma bsim_2074_00 : halts (TM_from_str "1RB0RE_0RC1RF_1LD0RG_1LA0RE_0LD0LC_0RA0RB_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29681954). vm_cast_no_check (eq_refl (Some true)). Qed.
