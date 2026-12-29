(* BSIM7_551.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 551) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65157254751 ops=1100421 p=12 *)
Lemma bsim_551_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC1LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100437). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27067145295 ops=1103682 p=8 *)
Lemma bsim_551_01 : halts (TM_from_str "1RB---_1LC1LD_1RD1RC_1RE0LB_1LD1RF_0RG0LA_0RC1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1103698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27067145295 ops=1103682 p=8 *)
Lemma bsim_551_02 : halts (TM_from_str "1RB---_1LC1LD_1RD1RC_1RE0LB_1LD1RF_0RG1LA_0RC1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1103698). vm_cast_no_check (eq_refl (Some true)). Qed.
