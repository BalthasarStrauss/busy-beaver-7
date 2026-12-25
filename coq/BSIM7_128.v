(* BSIM7_128.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=598129827434 ops=48110405 p=12 *)
Lemma bsim_128_00 : halts (TM_from_str "1RB1RC_0RC1LB_0LD0RA_1LE1RG_1RD0LF_0LG---_0LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=250982239213785 ops=87501152 p=12 *)
Lemma bsim_128_01 : halts (TM_from_str "1RB1RD_0RC0RG_1RD1LE_1LC1RF_1LC0LC_1RA0LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 87501168). vm_cast_no_check (eq_refl (Some true)). Qed.
