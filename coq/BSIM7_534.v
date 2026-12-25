(* BSIM7_534.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72850525330 ops=26475408 p=12 *)
Lemma bsim_534_00 : halts (TM_from_str "1RB1LG_1RC1RA_1LD0LB_1LE1LD_0RF1RA_---1RE_0LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26475424). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64153802357 ops=26739818 p=10 *)
Lemma bsim_534_01 : halts (TM_from_str "1RB1LB_1LC---_1LE1LD_0RA1RG_0RF1LG_0LC1RF_0LF0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26739834). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36598265171 ops=26768423 p=12 *)
Lemma bsim_534_02 : halts (TM_from_str "1RB1LF_1LC1RC_0RE0RD_1LA0LE_1LD1RC_0LG0LC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26768439). vm_cast_no_check (eq_refl (Some true)). Qed.
