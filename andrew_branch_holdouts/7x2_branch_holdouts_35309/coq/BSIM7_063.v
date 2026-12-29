(* BSIM7_063.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 63) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11598216999 ops=335364 p=9 *)
Lemma bsim_063_00 : halts (TM_from_str "1RB0LA_1RC0RG_1LD0RE_1LB1LA_---1RF_1RG0LC_1RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 335380). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=626709510 ops=341544 p=8 *)
Lemma bsim_063_01 : ~ halts (TM_from_str "1RB0LA_1RC0RB_0RD1RF_1LE1LA_0LF---_0RE0RG_1LG1RA") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 341560). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=13101018369 ops=344201 p=12 *)
Lemma bsim_063_02 : halts (TM_from_str "1RB1LF_1RC0LE_1RD1RG_1LE0RG_---0LA_0LB1RE_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 344217). vm_cast_no_check (eq_refl (Some true)). Qed.
