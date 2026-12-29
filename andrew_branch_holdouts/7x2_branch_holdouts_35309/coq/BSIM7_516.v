(* BSIM7_516.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=270585497692 ops=977950 p=12 *)
Lemma bsim_516_00 : halts (TM_from_str "1RB1LE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977966). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=270585497692 ops=977950 p=12 *)
Lemma bsim_516_01 : halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977966). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152822039926 ops=978802 p=10 *)
Lemma bsim_516_02 : halts (TM_from_str "1RB---_1RC1LF_1RD0RG_0RE0RC_1LE1RB_1RD0LF_0RA0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 978818). vm_cast_no_check (eq_refl (Some true)). Qed.
