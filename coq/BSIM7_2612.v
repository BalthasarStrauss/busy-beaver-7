(* BSIM7_2612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61057686452 ops=29825406 p=12 *)
Lemma bsim_2612_00 : halts (TM_from_str "1RB0RG_1RC1RD_1RD1LA_1RE1RC_1LF0RC_0LC1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29825422). vm_cast_no_check (eq_refl (Some true)). Qed.
