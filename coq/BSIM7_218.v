(* BSIM7_218.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=271004401095363 ops=69503209 p=12 *)
Lemma bsim_218_00 : halts (TM_from_str "1RB1RE_0RC1RA_1RD0LA_1LE0RG_---1LF_1LA0LF_1RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69503225). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68664540624 ops=75833706 p=11 *)
Lemma bsim_218_01 : halts (TM_from_str "1RB---_1RC1LB_1RD1RF_1LE1RA_1LB0LE_1RG0LC_0LB0RC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 75833722). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=258086980969277 ops=81806859 p=7 *)
Lemma bsim_218_02 : halts (TM_from_str "1RB0RD_1RC0LB_1LD0RE_---1LB_0LA1RF_1LG1LF_0RA1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 81806875). vm_cast_no_check (eq_refl (Some true)). Qed.
