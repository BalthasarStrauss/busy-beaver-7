(* BSIM7_077.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 77) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13362959971 ops=360177 p=12 *)
Lemma bsim_077_00 : halts (TM_from_str "1RB0RA_0RC0LC_1LD1RE_1RE0LF_1LB0RE_1RA0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 360193). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10027033649 ops=360268 p=12 *)
Lemma bsim_077_01 : halts (TM_from_str "1RB1LF_0RC0LC_1LD1RE_1RE1LA_1LB0RE_1RG1RF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 360284). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22481088492 ops=366010 p=12 *)
Lemma bsim_077_02 : halts (TM_from_str "1RB1LF_1LC0RA_0LD1LC_1LE1RD_1LA0LA_0RB0LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 366026). vm_cast_no_check (eq_refl (Some true)). Qed.
