(* BSIM7_559.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12716281751 ops=1124616 p=12 *)
Lemma bsim_559_00 : halts (TM_from_str "1RB---_0RC0LC_1RD0RF_1LE1RG_1RB0LD_1RE1RA_0LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1124632). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12716281769 ops=1124616 p=12 *)
Lemma bsim_559_01 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0RG_0LA1LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1124632). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12716281757 ops=1124616 p=12 *)
Lemma bsim_559_02 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA1RF_1RA0RG_0LA1LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1124632). vm_cast_no_check (eq_refl (Some true)). Qed.
