(* BSIM7_981.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77185945707315 ops=30997242 p=7 *)
Lemma bsim_981_00 : halts (TM_from_str "1RB0RC_1LC1LB_1RD0LB_---0LE_1RG1RF_1RE0RE_0LG1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30997258). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=155407218885945 ops=31024847 p=12 *)
Lemma bsim_981_01 : halts (TM_from_str "1RB---_1RC0LD_0LD0RE_1LF1LC_0RF1RE_1RG1RB_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31024863). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=114935723144895 ops=31099287 p=12 *)
Lemma bsim_981_02 : halts (TM_from_str "1RB0LG_0RC0LF_0LD1LA_0RE1LF_1LC---_0LA0RA_1RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31099303). vm_cast_no_check (eq_refl (Some true)). Qed.
