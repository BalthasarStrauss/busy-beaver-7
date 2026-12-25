(* BSIM7_300.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172624435412039 ops=33894237 p=12 *)
Lemma bsim_300_00 : halts (TM_from_str "1RB1LE_0LC0RB_1LF0RD_1RE0RC_1RF0LE_1LA1RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33894253). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51061016442888 ops=34789061 p=12 *)
Lemma bsim_300_01 : halts (TM_from_str "1RB1LF_0LC0RB_0RE1LD_1LC---_1RB1LF_0LG0LB_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34789077). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16315712470215 ops=39101065 p=12 *)
Lemma bsim_300_02 : halts (TM_from_str "1RB0LE_1RC0RE_1LD---_1LE1LD_1RA1RF_1RG0LD_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39101081). vm_cast_no_check (eq_refl (Some true)). Qed.
