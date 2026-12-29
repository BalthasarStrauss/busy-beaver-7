(* BSIM7_576.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77618655010 ops=1227757 p=12 *)
Lemma bsim_576_00 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE0RD_0LB0LF_---0RC_0LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1227773). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77618655016 ops=1227757 p=12 *)
Lemma bsim_576_01 : halts (TM_from_str "1RB1LG_0LC1LB_1RD1LA_1RE0RD_0LB0LF_---0RC_0LE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1227773). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=110200367895 ops=1228649 p=8 *)
Lemma bsim_576_02 : halts (TM_from_str "1RB0LA_0RC0LB_1LC1RD_0RF0RE_1RG1LF_1LA---_1RA0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1228665). vm_cast_no_check (eq_refl (Some true)). Qed.
