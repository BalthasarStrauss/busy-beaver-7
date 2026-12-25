(* BSIM7_272.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081338230092 ops=34904706 p=12 *)
Lemma bsim_272_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0LG_1LG1LE_0LF---_0RB0LC_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34904722). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=103115761718764 ops=38411477 p=12 *)
Lemma bsim_272_01 : halts (TM_from_str "1RB---_0RC1RB_1RD0RG_1RE1LB_1LF0LE_1RB1LE_0LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38411493). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=131123351143101 ops=50138913 p=12 *)
Lemma bsim_272_02 : halts (TM_from_str "1RB1LD_1LC0RG_0LA1LD_1LE---_0RF1LB_1RB1LF_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 50138929). vm_cast_no_check (eq_refl (Some true)). Qed.
