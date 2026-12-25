(* BSIM7_718.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 718) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=25475368572 ops=1576670 p=4 *)
Lemma bsim_718_00 : ~ halts (TM_from_str "1RB1LG_0RC---_1RD1RE_0RE0LF_1LF1RB_0LA1RF_0LD1LF") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 1576686). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=49247868803508 ops=20084569 p=12 *)
Lemma bsim_718_01 : halts (TM_from_str "1RB0RC_0LC0LB_1RE1RD_1LB---_0RF1RG_1RA1LF_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20084585). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16612138033600 ops=20227490 p=12 *)
Lemma bsim_718_02 : halts (TM_from_str "1RB0LB_1RC0RG_1LD0RB_1RE0LC_---0LF_1RG1LF_0RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20227506). vm_cast_no_check (eq_refl (Some true)). Qed.
