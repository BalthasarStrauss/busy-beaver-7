(* BSIM7_832.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=146420146960 ops=43212732 p=12 *)
Lemma bsim_832_00 : halts (TM_from_str "1RB1LF_1RC1LD_0RD1LB_1RE0LB_0LA1RD_1LC0LG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43212748). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152855789409274 ops=43238892 p=12 *)
Lemma bsim_832_01 : halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_1LC0LD_1RF1RG_1LA0LE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43238908). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=130514310525378 ops=43248552 p=10 *)
Lemma bsim_832_02 : halts (TM_from_str "1RB---_1RC1RD_1LC0RB_0RE0LF_1LF0LG_0LG0LA_0RA0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43248568). vm_cast_no_check (eq_refl (Some true)). Qed.
