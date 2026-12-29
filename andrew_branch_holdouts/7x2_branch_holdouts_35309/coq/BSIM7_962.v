(* BSIM7_962.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146598231058 ops=1746995 p=12 *)
Lemma bsim_962_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1RB_1LE0LB_0LA1LC_0LA0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1747011). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=122162249820 ops=1790230 p=12 *)
Lemma bsim_962_01 : halts (TM_from_str "1RB---_0RC0LF_1RD0RA_1RE1RG_1LF1RB_1RG1LE_0RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1790246). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=187185503670 ops=1790959 p=12 *)
Lemma bsim_962_02 : halts (TM_from_str "1RB---_0RC0RF_1RD0LA_1RE0RA_1RF1RB_1LG0LF_1RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1790975). vm_cast_no_check (eq_refl (Some true)). Qed.
