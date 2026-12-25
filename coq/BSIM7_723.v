(* BSIM7_723.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 723) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39921223959 ops=21211496 p=12 *)
Lemma bsim_723_00 : halts (TM_from_str "1RB1RE_0LC1RA_---1LD_0LE0LA_0RA1LF_1LC0LG_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211512). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=99804362179706 ops=21316097 p=12 *)
Lemma bsim_723_01 : halts (TM_from_str "1RB---_1RC0RC_1LD1RC_1RF0LE_1RD0LC_1RG0RD_0RA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21316113). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21263391632098 ops=21652704 p=12 *)
Lemma bsim_723_02 : halts (TM_from_str "1RB0RA_1RC1LE_1LD1RG_1LA1LB_0LF1LB_0LD0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21652720). vm_cast_no_check (eq_refl (Some true)). Qed.
