(* BSIM7_552.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27067239807 ops=1103682 p=8 *)
Lemma bsim_552_00 : halts (TM_from_str "1RB---_1LC1LD_1RD1RC_1RE0LB_1LF1RG_0RC1RB_0RF0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1103698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27067239807 ops=1103682 p=8 *)
Lemma bsim_552_01 : halts (TM_from_str "1RB---_1LC1LD_1RD1RC_1RE0LB_1LF1RG_0RC1RB_0RF1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1103698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46602638718 ops=1114447 p=12 *)
Lemma bsim_552_02 : halts (TM_from_str "1RB---_0RC0RB_1LD1RB_1LE1LA_1LF0LD_0LG0RG_1RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.
