(* BSIM7_772.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123121500163 ops=1512876 p=12 *)
Lemma bsim_772_00 : halts (TM_from_str "1RB1LG_1RC0RB_0RD0LF_0LE---_1LF0LE_0LA0RA_1LF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512892). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900593929 ops=1512877 p=12 *)
Lemma bsim_772_01 : halts (TM_from_str "1RB1LC_1RC0RB_1LD1LE_0LA0RA_0LG1RF_---0LD_1LD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512893). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184684492277 ops=1526277 p=12 *)
Lemma bsim_772_02 : halts (TM_from_str "1RB0LA_0RC1RE_0LD1RF_1LE0RG_---0LA_1RD1LA_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.
