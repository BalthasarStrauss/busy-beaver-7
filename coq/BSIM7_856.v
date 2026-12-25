(* BSIM7_856.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=424274533816718 ops=47653013 p=12 *)
Lemma bsim_856_00 : halts (TM_from_str "1RB1LB_1LB1LC_1RD1LG_0LG1RE_---1RF_1RD0RD_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47653029). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=606106428908206 ops=47653023 p=12 *)
Lemma bsim_856_01 : halts (TM_from_str "1RB1LB_1RC1LD_0LD1RA_1RE1LC_0LC1RF_---1RG_0RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47653039). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=104956943771 ops=47826878 p=6 *)
Lemma bsim_856_02 : halts (TM_from_str "1RB1LB_0LC0RB_0RF1LD_0LE---_1LF0LG_1RB1LE_1LE1LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47826894). vm_cast_no_check (eq_refl (Some true)). Qed.
