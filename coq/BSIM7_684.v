(* BSIM7_684.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149697188883 ops=25048937 p=12 *)
Lemma bsim_684_00 : halts (TM_from_str "1RB0LE_1RC1RA_1LD---_0RE1LA_1LF1RD_1LA0LG_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25048953). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35757420751812 ops=25066427 p=9 *)
Lemma bsim_684_01 : halts (TM_from_str "1RB0LB_1RC1LF_1LD0RC_1LE0RD_1LA1LG_1LC0LA_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25066443). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33891170947299 ops=25216847 p=12 *)
Lemma bsim_684_02 : halts (TM_from_str "1RB---_0RC0RD_1LB1LC_0RG1RE_1RA0LF_1LE1LG_0LE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216863). vm_cast_no_check (eq_refl (Some true)). Qed.
