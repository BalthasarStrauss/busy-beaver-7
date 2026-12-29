(* BSIM7_285.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 285) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18863847873 ops=554911 p=12 *)
Lemma bsim_285_00 : halts (TM_from_str "1RB1RA_0LC0LE_1LA1LD_1LC1LB_1LG1RF_0RA---_1RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 554927). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18863973857 ops=554911 p=12 *)
Lemma bsim_285_01 : halts (TM_from_str "1RB1RA_0LC0LE_1LA1LD_1LC1LB_1LG1RF_0RA---_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 554927). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12194414669 ops=557179 p=12 *)
Lemma bsim_285_02 : halts (TM_from_str "1RB1RF_1RC0LD_1LD---_1LE1LD_1RA0LD_1RG0RE_1RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 557195). vm_cast_no_check (eq_refl (Some true)). Qed.
