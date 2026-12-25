(* BSIM7_209.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7614789115700 ops=21242194 p=8 *)
Lemma bsim_209_00 : halts (TM_from_str "1RB1LG_0LC1RF_1LD1RC_---0LE_1LA1RB_0RB1RF_1LB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21242210). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49691471348 ops=22379501 p=12 *)
Lemma bsim_209_01 : halts (TM_from_str "1RB1LD_1RC1RE_0LA1RB_0LE0LB_0RB1LF_1LG0RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=164995784788222 ops=34120065 p=12 *)
Lemma bsim_209_02 : halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE0LF_0RB0LA_1LG0LB_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34120081). vm_cast_no_check (eq_refl (Some true)). Qed.
