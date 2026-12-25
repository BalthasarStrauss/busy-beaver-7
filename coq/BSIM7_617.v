(* BSIM7_617.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158219959863 ops=65022409 p=12 *)
Lemma bsim_617_00 : halts (TM_from_str "1RB1RD_0LC0RE_1LD1LC_1RA0LE_1RF1LD_1RG1RD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65022425). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=237605871159 ops=65088815 p=12 *)
Lemma bsim_617_01 : halts (TM_from_str "1RB1RD_0LC---_1LE1LD_1LC0RG_1RF0LG_0RA1RF_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65088831). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=237605871090 ops=65088815 p=12 *)
Lemma bsim_617_02 : halts (TM_from_str "1RB1RF_1LC0RG_0LD1LC_1LE1LF_0RA---_1RA0LG_0RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65088831). vm_cast_no_check (eq_refl (Some true)). Qed.
