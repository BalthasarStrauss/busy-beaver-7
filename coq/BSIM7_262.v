(* BSIM7_262.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32229058455006 ops=20298482 p=12 *)
Lemma bsim_262_00 : halts (TM_from_str "1RB1RF_0LC1RE_1RD1LC_0LA1LB_1RG0LD_1RA0RF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20298498). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39526473511 ops=21821001 p=12 *)
Lemma bsim_262_01 : halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE---_1LA1LF_1LE1LG_0LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21821017). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101037682699603 ops=43355621 p=12 *)
Lemma bsim_262_02 : halts (TM_from_str "1RB1LE_0LC0LG_1LE1RD_0RC0RD_1RF0LG_0LA1LF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43355637). vm_cast_no_check (eq_refl (Some true)). Qed.
