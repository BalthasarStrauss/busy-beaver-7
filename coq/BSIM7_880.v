(* BSIM7_880.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21904813146974 ops=28268406 p=12 *)
Lemma bsim_880_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_1RB0LB_0RC---_0LC1RG_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28268422). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96604232779233 ops=28570677 p=12 *)
Lemma bsim_880_01 : halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_1LF1LE_1LD0RG_1RE0LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28570693). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50923298921361 ops=28846097 p=8 *)
Lemma bsim_880_02 : halts (TM_from_str "1RB0RD_0RC0LC_1RD0LE_1LC1RF_1LC0LE_0RG---_1RA0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28846113). vm_cast_no_check (eq_refl (Some true)). Qed.
