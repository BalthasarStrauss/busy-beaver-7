(* BSIM7_727.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23304064108297 ops=23058676 p=8 *)
Lemma bsim_727_00 : halts (TM_from_str "1RB1RG_1RC0RG_1LD1RA_1RF0LE_0LD1LE_1LC---_1LF1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058692). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33913936232523 ops=23060615 p=12 *)
Lemma bsim_727_01 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1RG1LE_1RD0LC_---0RA_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060631). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24788389028787 ops=23082816 p=7 *)
Lemma bsim_727_02 : halts (TM_from_str "1RB---_1RC0LF_0RD1RD_1RE0RB_0RF1RA_1LG1RA_1LD0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23082832). vm_cast_no_check (eq_refl (Some true)). Qed.
