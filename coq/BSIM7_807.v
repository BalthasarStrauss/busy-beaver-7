(* BSIM7_807.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54056799836196 ops=28084756 p=12 *)
Lemma bsim_807_00 : halts (TM_from_str "1RB0RF_1LC0RF_0LD0LB_1LE1LG_1RF1LA_0LA1RE_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28084772). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=95919416255 ops=28299632 p=12 *)
Lemma bsim_807_01 : ~ halts (TM_from_str "1RB0LF_0RC1LE_1RD---_1RE1RD_0LF0RA_0LA1LG_1LA0LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 28299648). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=74425094295 ops=28309668 p=12 *)
Lemma bsim_807_02 : halts (TM_from_str "1RB0RD_1LC1LG_0LD1LB_1RE1LF_0RA1LF_0LD1RB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28309684). vm_cast_no_check (eq_refl (Some true)). Qed.
