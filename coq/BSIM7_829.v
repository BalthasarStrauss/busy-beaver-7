(* BSIM7_829.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42753204044218 ops=41202548 p=12 *)
Lemma bsim_829_00 : halts (TM_from_str "1RB0RD_1RC0RA_1LD1LC_1RE0LC_0RG1RF_0RD1RA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41202564). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125327469403458 ops=41304353 p=12 *)
Lemma bsim_829_01 : halts (TM_from_str "1RB0LF_1RC1RG_0RD0LG_1LE0RD_1LA1LC_---0LD_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41304369). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42753204044254 ops=41322487 p=12 *)
Lemma bsim_829_02 : halts (TM_from_str "1RB0LD_0RC1RE_0LD---_1LA1LD_0RA1RF_1RG0RA_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41322503). vm_cast_no_check (eq_refl (Some true)). Qed.
