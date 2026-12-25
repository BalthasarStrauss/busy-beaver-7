(* BSIM7_747.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51796055193787 ops=32293359 p=10 *)
Lemma bsim_747_00 : halts (TM_from_str "1RB1LF_1LC0RE_1RG1LD_1LA0LA_1RB1RE_0LC1LB_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32293375). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=106163849266766 ops=32355793 p=10 *)
Lemma bsim_747_01 : halts (TM_from_str "1RB1LF_0LC1LD_---1LD_0LE0RG_1RF1LB_1LA0RC_0RD1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32355809). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=85163119650845 ops=32385220 p=12 *)
Lemma bsim_747_02 : halts (TM_from_str "1RB0LD_1RC1LF_0RD0RC_1LE1LB_0RB---_1RG0LA_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32385236). vm_cast_no_check (eq_refl (Some true)). Qed.
