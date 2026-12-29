(* BSIM7_100.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=8599118293 ops=420613 p=12 *)
Lemma bsim_100_00 : ~ halts (TM_from_str "1RB1LF_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LG1RA_0RC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420629). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=8598461769 ops=420613 p=12 *)
Lemma bsim_100_01 : ~ halts (TM_from_str "1RB1LF_1RC0RF_1LD1LE_1RE0LC_1RF0RD_1LG1RA_1RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420629). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=8598461769 ops=420613 p=12 *)
Lemma bsim_100_02 : ~ halts (TM_from_str "1RB1LF_1RC0RG_1LD1LE_1RE0LC_1RF0RD_---1RA_1LE1RA") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420629). vm_cast_no_check (eq_refl (Some false)). Qed.
