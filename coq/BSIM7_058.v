(* BSIM7_058.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 58) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193945285226833 ops=54589052 p=7 *)
Lemma bsim_058_00 : halts (TM_from_str "1RB1RF_0RC1RG_1LC1RD_1LE0LD_1RC1RA_0RG---_0RB1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 54589068). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54504630987 ops=54869837 p=12 *)
Lemma bsim_058_01 : halts (TM_from_str "1RB0RF_1LC1RB_1RD0LD_0LE1LD_1RE0RA_0RG1RB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54869853). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=181786386265 ops=55228455 p=12 *)
Lemma bsim_058_02 : halts (TM_from_str "1RB0RF_1LC1RG_---1LD_0RE0LA_0LF1RA_1LD1LE_0RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55228471). vm_cast_no_check (eq_refl (Some true)). Qed.
