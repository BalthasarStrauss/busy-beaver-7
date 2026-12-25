(* BSIM7_536.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=62408225074 ops=27008499 p=12 *)
Lemma bsim_536_00 : ~ halts (TM_from_str "1RB1RA_1LC1LB_0LE1LD_1RA0LC_1RF0RE_1RG---_0LB0RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 27008515). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=25136217740 ops=27586182 p=12 *)
Lemma bsim_536_01 : halts (TM_from_str "1RB0LB_1LC1LB_1RE1LD_1LA1LE_---0RF_1LD0RG_1LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27586198). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51850415915 ops=27960104 p=12 *)
Lemma bsim_536_02 : halts (TM_from_str "1RB1LF_1LC1RB_1LA1LD_1LC1RE_1RC0RD_0LG1LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27960120). vm_cast_no_check (eq_refl (Some true)). Qed.
