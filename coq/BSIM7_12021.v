(* BSIM7_12021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63854318483208 ops=31345352 p=6 *)
Lemma bsim_12021_00 : halts (TM_from_str "1RB0RG_0LC0LB_1RE1RD_1LB---_0RF1RC_1RA0RF_1RE0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31345368). vm_cast_no_check (eq_refl (Some true)). Qed.
