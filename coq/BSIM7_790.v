(* BSIM7_790.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 790) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16680171369118 ops=20753519 p=12 *)
Lemma bsim_790_00 : halts (TM_from_str "1RB1LC_0LA0RD_1LA1LE_0RB1LA_0RA1LF_1LG0LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20753535). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=164671106522153 ops=20760917 p=12 *)
Lemma bsim_790_01 : halts (TM_from_str "1RB0LA_1LC---_0RD1LC_1RE1RD_0RF1RG_0LG1RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760933). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17738745303808 ops=20841147 p=12 *)
Lemma bsim_790_02 : halts (TM_from_str "1RB1LF_0RC1RE_1RD0LA_0RE1RG_0LF1RB_1LA1RC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20841163). vm_cast_no_check (eq_refl (Some true)). Qed.
