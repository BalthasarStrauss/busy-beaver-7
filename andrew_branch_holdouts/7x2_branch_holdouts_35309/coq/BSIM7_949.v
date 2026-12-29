(* BSIM7_949.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92348171931 ops=1632995 p=12 *)
Lemma bsim_949_00 : halts (TM_from_str "1RB0LB_1LC0RG_---1RD_1RF1LE_0LE0LD_1RA0RB_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633011). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153907961022 ops=1632995 p=12 *)
Lemma bsim_949_01 : halts (TM_from_str "1RB0LF_1LC0RG_0LC0LD_1RE1LC_1RA0RF_---0RE_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633011). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92347210994 ops=1632995 p=12 *)
Lemma bsim_949_02 : halts (TM_from_str "1RB0LF_1LC0RG_0LC0LD_1RE1LC_1RA0RF_---0RG_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633011). vm_cast_no_check (eq_refl (Some true)). Qed.
