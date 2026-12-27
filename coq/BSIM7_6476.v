(* BSIM7_6476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168673158812286 ops=34098350 p=12 *)
Lemma bsim_6476_00 : halts (TM_from_str "1RB---_0RC1LE_1LD0LG_1RE0RD_0RF1RC_1LG1LA_0LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34098366). vm_cast_no_check (eq_refl (Some true)). Qed.
