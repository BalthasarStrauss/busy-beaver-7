(* BSIM7_800.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31623494666289 ops=24870038 p=12 *)
Lemma bsim_800_00 : halts (TM_from_str "1RB0LD_0RC1RE_1LD0LB_1LA0LD_1LF---_0RG1RF_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24870054). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66694697223934 ops=24902611 p=9 *)
Lemma bsim_800_01 : halts (TM_from_str "1RB1LA_0RC0RF_1RD1RG_1LE0LD_0RF0LE_1LD1RA_---0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24902627). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57310823640239 ops=24931179 p=12 *)
Lemma bsim_800_02 : halts (TM_from_str "1RB0LD_0RC0RB_0RD0LE_1RE1LF_1LA1LE_1LG0LE_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24931195). vm_cast_no_check (eq_refl (Some true)). Qed.
