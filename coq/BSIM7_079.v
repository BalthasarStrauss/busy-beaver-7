(* BSIM7_079.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 79) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=204032336060 ops=74710845 p=12 *)
Lemma bsim_079_00 : halts (TM_from_str "1RB1RE_1RC---_1LD1RG_0LE1RA_0RF1LD_1RD1LG_1LF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74710861). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203957434572 ops=74710941 p=12 *)
Lemma bsim_079_01 : halts (TM_from_str "1RB1RF_1RC0LE_1LD1RB_0LA1LD_1RD1LB_0RG1LE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74710957). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203957496016 ops=74711199 p=12 *)
Lemma bsim_079_02 : halts (TM_from_str "1RB0RD_1RC0LF_1LD1RB_0RG1LE_0LA1LE_1LD1LB_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74711215). vm_cast_no_check (eq_refl (Some true)). Qed.
