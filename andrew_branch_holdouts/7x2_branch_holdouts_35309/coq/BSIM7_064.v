(* BSIM7_064.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 64) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24622887364 ops=349008 p=12 *)
Lemma bsim_064_00 : halts (TM_from_str "1RB1LF_0LC1RA_---1LD_1LE0LG_1LA0RE_1LC1RE_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 349024). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14466966673 ops=352011 p=10 *)
Lemma bsim_064_01 : halts (TM_from_str "1RB1RA_1LB0LC_1RD1LG_1RE---_0RD0RF_0RB0RA_1RF1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 352027). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14466966617 ops=352011 p=10 *)
Lemma bsim_064_02 : halts (TM_from_str "1RB1RA_1LB0LC_1RD1LG_1RE---_1RD0RF_0RB0RA_1RF1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 352027). vm_cast_no_check (eq_refl (Some true)). Qed.
