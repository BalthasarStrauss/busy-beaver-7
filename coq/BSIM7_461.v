(* BSIM7_461.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737639350706 ops=88678096 p=12 *)
Lemma bsim_461_00 : halts (TM_from_str "1RB---_0RC0RB_1RD0LA_1LE1RB_1LG1LF_0LE0LF_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 88678112). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=148019798412 ops=88784010 p=9 *)
Lemma bsim_461_01 : halts (TM_from_str "1RB1LC_1LA1RE_1LD0RB_0RC0LF_1RC1RE_---0LG_1RC1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784026). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36991070047 ops=91383591 p=6 *)
Lemma bsim_461_02 : halts (TM_from_str "1RB1LA_1LC1RE_1LD1LC_1RE0LC_---0RF_1LB1RG_1RC1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 91383607). vm_cast_no_check (eq_refl (Some true)). Qed.
