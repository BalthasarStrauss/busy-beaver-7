(* BSIM7_18340.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=14289822678 ops=512998 p=12 *)
Lemma bsim_18340_00 : ~ halts (TM_from_str "1RB1LE_0LC1RG_0RB1RD_1LA1RF_1RC0LA_0LA1RC_0RA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 513014). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=10314250055 ops=864087 p=8 *)
Lemma bsim_18340_01 : ~ halts (TM_from_str "1RB1RA_1LC0RA_1LG0LD_1RE0LB_0LF1RG_---1LD_1RA1LE") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 864103). vm_cast_no_check (eq_refl (Some false)). Qed.
