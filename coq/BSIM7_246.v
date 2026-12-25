(* BSIM7_246.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773890379761 ops=29471573 p=12 *)
Lemma bsim_246_00 : halts (TM_from_str "1RB---_0RC0RA_1RD0LF_1LE0RG_0LF0LE_1RB1RD_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=512588956920 ops=48743248 p=12 *)
Lemma bsim_246_01 : halts (TM_from_str "1RB1LC_1LA1RD_0LD---_0LE0RE_0LB0RF_1RG0RF_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=213479868739575 ops=59414302 p=12 *)
Lemma bsim_246_02 : halts (TM_from_str "1RB1LE_1LC0RB_1RD0LC_1LA0LF_0LD0LG_1RA0RA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59414318). vm_cast_no_check (eq_refl (Some true)). Qed.
