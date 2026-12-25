(* BSIM7_816.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43412056196926 ops=32553833 p=12 *)
Lemma bsim_816_00 : halts (TM_from_str "1RB0LG_0RC0RB_1LD1RB_0LE1LE_0LA1RF_1LD1LF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32553849). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=553080455934 ops=33328050 p=12 *)
Lemma bsim_816_01 : halts (TM_from_str "1RB0LF_1LC0RA_0LD1LC_1LE0RG_1LF0LC_1LA1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33328066). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=105590011372254 ops=33595797 p=12 *)
Lemma bsim_816_02 : halts (TM_from_str "1RB1LF_0LC1LE_---1LD_1RE0LG_1LF1RF_1LC0RE_1LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33595813). vm_cast_no_check (eq_refl (Some true)). Qed.
