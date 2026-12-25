(* BSIM7_658.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49139548426406 ops=29752861 p=6 *)
Lemma bsim_658_00 : halts (TM_from_str "1RB1LG_1RC0LG_0RD1RA_1RE1RB_1LE1LF_1LA---_0LB0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29752877). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=166209242983 ops=29782082 p=12 *)
Lemma bsim_658_01 : halts (TM_from_str "1RB0RD_1RC1RA_0LA1LA_1RE0LD_1LF1RG_---0LC_0RE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29782098). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77710918081540 ops=29875087 p=12 *)
Lemma bsim_658_02 : halts (TM_from_str "1RB0LB_1RC0LC_1LD0RG_1LA0LE_0LD1LF_1RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29875103). vm_cast_no_check (eq_refl (Some true)). Qed.
