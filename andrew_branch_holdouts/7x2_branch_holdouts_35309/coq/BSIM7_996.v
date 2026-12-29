(* BSIM7_996.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=194212062227 ops=1970670 p=12 *)
Lemma bsim_996_00 : halts (TM_from_str "1RB0LA_1RC1RG_0LD1LC_1RG1LE_1RC0LF_1LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1970686). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=199542358604 ops=1972009 p=12 *)
Lemma bsim_996_01 : halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE1RF_1LC0LE_1RG0RA_0RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1972025). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=275501179139 ops=1990277 p=12 *)
Lemma bsim_996_02 : halts (TM_from_str "1RB---_0RC0LB_1LD0RE_0LD1LE_1RF1RB_1RC0LG_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1990293). vm_cast_no_check (eq_refl (Some true)). Qed.
