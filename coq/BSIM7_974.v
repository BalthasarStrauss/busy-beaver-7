(* BSIM7_974.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139707788385495 ops=29418341 p=12 *)
Lemma bsim_974_00 : halts (TM_from_str "1RB0LF_0RC0RA_1LD0RG_0LE1RA_1LA0RC_1RA0LC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29418357). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58773890379761 ops=29471573 p=12 *)
Lemma bsim_974_01 : halts (TM_from_str "1RB---_0RC0RA_1RD0LA_1LE0RG_0LF0LE_1RB1RD_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70528713524806 ops=29471585 p=12 *)
Lemma bsim_974_02 : halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_1RE1RB_0RA0RG_1LE1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.
