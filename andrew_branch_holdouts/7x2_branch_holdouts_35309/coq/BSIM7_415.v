(* BSIM7_415.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61088407370 ops=744158 p=10 *)
Lemma bsim_415_00 : halts (TM_from_str "1RB0RG_1LC1RB_0LA1LD_0RE0LC_---1LF_1LG1LE_1RA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744174). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=82719102372 ops=751838 p=12 *)
Lemma bsim_415_01 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_0LG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 751854). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=82719102437 ops=751838 p=12 *)
Lemma bsim_415_02 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RF0RE_1LB0RC_1RA0RG_1LG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 751854). vm_cast_no_check (eq_refl (Some true)). Qed.
