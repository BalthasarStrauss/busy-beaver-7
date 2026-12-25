(* BSIM7_239.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735468105044 ops=28227886 p=12 *)
Lemma bsim_239_00 : halts (TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA1RG_1RA1LF_0RC1RC_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28227902). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=105387218699322 ops=54016742 p=12 *)
Lemma bsim_239_01 : halts (TM_from_str "1RB1RA_1LC1RE_0RA0LD_1RD1LB_---0LF_1LC1RG_1RF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54016758). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=193061211824798 ops=58061476 p=12 *)
Lemma bsim_239_02 : halts (TM_from_str "1RB0RD_0RC1RG_1LC1RA_1RE1LE_1LF1RE_1RB0LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58061492). vm_cast_no_check (eq_refl (Some true)). Qed.
