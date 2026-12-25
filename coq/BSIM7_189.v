(* BSIM7_189.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43926864097412 ops=29526374 p=10 *)
Lemma bsim_189_00 : halts (TM_from_str "1RB1RF_1RC0RG_1LD0RA_1RA0LE_0LD1RC_1RD1LB_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29526390). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31923332576264 ops=33065193 p=12 *)
Lemma bsim_189_01 : halts (TM_from_str "1RB0LF_1RC1RA_1LD0LB_0LE1LD_1LA1RE_1LG0RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46964579758 ops=46365080 p=12 *)
Lemma bsim_189_02 : halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0RE0LD_0LC1RF_0RB1RA_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46365096). vm_cast_no_check (eq_refl (Some true)). Qed.
