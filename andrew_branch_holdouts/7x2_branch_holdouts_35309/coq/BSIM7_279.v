(* BSIM7_279.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57912983887 ops=546174 p=12 *)
Lemma bsim_279_00 : halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE0RE_0LA0LB_0RC0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 546190). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57912983880 ops=546174 p=12 *)
Lemma bsim_279_01 : halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE0RG_0LA0LB_0RC0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 546190). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57912983881 ops=546174 p=12 *)
Lemma bsim_279_02 : halts (TM_from_str "1RB0LC_0RC0LG_1LD0RF_1LE1LB_0LA0LB_0RC0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 546190). vm_cast_no_check (eq_refl (Some true)). Qed.
