(* BSIM7_836.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 836) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78206120558465 ops=44037825 p=12 *)
Lemma bsim_836_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_0LA1LD_1LD0LF_1RA0LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44037841). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=171635372689808 ops=44067691 p=12 *)
Lemma bsim_836_01 : halts (TM_from_str "1RB---_1RC0RB_1RD1RB_0LE0LF_0RF1LE_0LA0LG_1LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44067707). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=521492850566957 ops=44164174 p=12 *)
Lemma bsim_836_02 : halts (TM_from_str "1RB0LA_1LC0RC_1RG1RD_1LE0RD_1LF0RF_1RA0LF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44164190). vm_cast_no_check (eq_refl (Some true)). Qed.
