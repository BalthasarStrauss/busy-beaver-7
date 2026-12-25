(* BSIM7_378.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105457192043 ops=42798409 p=12 *)
Lemma bsim_378_00 : halts (TM_from_str "1RB1LE_0RC1RF_1LD1RE_1LA1LC_0LD0LF_1LG1RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42798425). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=260546044238 ops=45566505 p=12 *)
Lemma bsim_378_01 : halts (TM_from_str "1RB0RC_1LA1RD_1RD1LB_---1RE_1RA1RF_1LB0LG_1LE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45566521). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125631687245 ops=48031275 p=12 *)
Lemma bsim_378_02 : halts (TM_from_str "1RB1RE_1LC1RF_1LE0RD_0LE1LB_1RA1LF_0RA0RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48031291). vm_cast_no_check (eq_refl (Some true)). Qed.
