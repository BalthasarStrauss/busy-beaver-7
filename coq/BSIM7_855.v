(* BSIM7_855.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50672968853 ops=47474621 p=6 *)
Lemma bsim_855_00 : halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1LA1LB_1LG1LD_1RB0RA_---1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47474637). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101572166019841 ops=47496740 p=12 *)
Lemma bsim_855_01 : halts (TM_from_str "1RB0LE_1RC0LF_1LD0RA_1LA1LC_1LD---_0LE1RG_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47496756). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=117207418806025 ops=47635040 p=12 *)
Lemma bsim_855_02 : halts (TM_from_str "1RB0LC_1LA0RD_1RA1RD_1LE1RF_1RC0LA_0RD0RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47635056). vm_cast_no_check (eq_refl (Some true)). Qed.
