(* BSIM7_633.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186785368 ops=21075990 p=12 *)
Lemma bsim_633_00 : halts (TM_from_str "1RB1RE_0RC1RA_1LC0LD_1RB1LD_1RF0LG_---0LB_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39910555069 ops=21212258 p=12 *)
Lemma bsim_633_01 : halts (TM_from_str "1RB1LC_0RC0RD_0LD1RG_1LE1LC_0RF1LD_---1RB_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63673147311 ops=21262169 p=8 *)
Lemma bsim_633_02 : halts (TM_from_str "1RB0LF_0RC0LG_1RD0LB_1RE1RB_1LA1RD_0LC1LD_---1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21262185). vm_cast_no_check (eq_refl (Some true)). Qed.
