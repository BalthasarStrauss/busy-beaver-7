(* BSIM7_616.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=316320285238 ops=65000952 p=12 *)
Lemma bsim_616_00 : halts (TM_from_str "1RB1RF_1LC0RC_0RE0RD_1LE1LB_1RG1LF_1RA0LC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158160159533 ops=65001359 p=12 *)
Lemma bsim_616_01 : halts (TM_from_str "1RB1LF_1RC0RD_0LD0LG_1RE1LD_---1RF_1RG0LA_1RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65001375). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158280155885 ops=65022409 p=12 *)
Lemma bsim_616_02 : halts (TM_from_str "1RB1RD_0LC0RE_1LD1LC_1RA0LE_0RF1LD_1RG1LD_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65022425). vm_cast_no_check (eq_refl (Some true)). Qed.
