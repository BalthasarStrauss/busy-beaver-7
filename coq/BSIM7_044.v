(* BSIM7_044.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 44) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64979281238346 ops=44891016 p=10 *)
Lemma bsim_044_00 : halts (TM_from_str "1RB1LF_1RC0RB_0RD0RE_1LE1LG_1LA1RA_0RC0LD_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44891032). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=81588097996 ops=45568233 p=12 *)
Lemma bsim_044_01 : halts (TM_from_str "1RB0RF_0RC1RA_1RD1RG_1LE---_1LB0LE_1LD1RA_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45568249). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97204401163518 ops=45634799 p=6 *)
Lemma bsim_044_02 : halts (TM_from_str "1RB0RA_1LC1RG_0RE0LD_0LB0LF_1RF1RE_0RA---_1LA1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45634815). vm_cast_no_check (eq_refl (Some true)). Qed.
