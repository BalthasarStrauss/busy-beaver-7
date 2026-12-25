(* BSIM7_255.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46726828932 ops=24958902 p=12 *)
Lemma bsim_255_00 : halts (TM_from_str "1RB0LD_0LC1RF_1LA1RD_0RE1LG_1LC1RD_1RA0RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24958918). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=71525433857776 ops=32607618 p=12 *)
Lemma bsim_255_01 : halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RG1RE_1LB1RF_---0RD_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32607634). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96247735196344 ops=32894423 p=8 *)
Lemma bsim_255_02 : halts (TM_from_str "1RB1RB_1RC1RD_1LD0LF_0RF1LE_1LC0LB_1LG0RA_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32894439). vm_cast_no_check (eq_refl (Some true)). Qed.
