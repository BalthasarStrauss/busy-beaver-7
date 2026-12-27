(* BSIM7_2802.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2802) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90240023845 ops=35134228 p=12 *)
Lemma bsim_2802_00 : halts (TM_from_str "1RB0LF_1LC1RC_0RA1LD_0LE1RG_1LC1LA_1LG---_0LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35134244). vm_cast_no_check (eq_refl (Some true)). Qed.
