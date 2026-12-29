(* BSIM7_15397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27831843418204 ops=22674299 p=12 *)
Lemma bsim_15397_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LA0LC_0RA0RD_1LF1RC_1LG0RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22674315). vm_cast_no_check (eq_refl (Some true)). Qed.
