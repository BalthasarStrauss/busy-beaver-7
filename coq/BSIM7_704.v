(* BSIM7_704.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 704) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672581548289 ops=34103007 p=7 *)
Lemma bsim_704_00 : halts (TM_from_str "1RB1RB_0RC1LD_1LB0LD_1LE0RD_1RA0LF_0LB1LG_1LE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47329051896743 ops=34258110 p=10 *)
Lemma bsim_704_01 : halts (TM_from_str "1RB1LE_1LC0RD_---1LA_1RB1RD_0LF1LG_1RE0LA_0LE0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34258126). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=40567197366182 ops=34260384 p=12 *)
Lemma bsim_704_02 : halts (TM_from_str "1RB1LC_1LC0RF_0LE0LD_0RE1LF_1LA1RE_1RG0RB_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34260400). vm_cast_no_check (eq_refl (Some true)). Qed.
