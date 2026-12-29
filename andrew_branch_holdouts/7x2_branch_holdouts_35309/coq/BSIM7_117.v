(* BSIM7_117.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086743 ops=447534 p=12 *)
Lemma bsim_117_00 : halts (TM_from_str "1RB1RD_1RC1RF_1LD0LC_1RB1LE_---0LC_0RG0RC_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086738 ops=447535 p=12 *)
Lemma bsim_117_01 : halts (TM_from_str "1RB0RG_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447551). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086738 ops=447535 p=12 *)
Lemma bsim_117_02 : halts (TM_from_str "1RB0RG_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0RC_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447551). vm_cast_no_check (eq_refl (Some true)). Qed.
