(* BSIM7_505.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39220137970 ops=22293003 p=12 *)
Lemma bsim_505_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RE_0LA1LD_0RG0LA_1RC0RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39209591174 ops=22293003 p=12 *)
Lemma bsim_505_01 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_1RE1LD_1RB1LB_0RG0LE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22293019). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50979049828 ops=22316822 p=12 *)
Lemma bsim_505_02 : halts (TM_from_str "1RB0RC_1LC1RA_0LD1LC_1LE1LA_1RF1RG_---0RE_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22316838). vm_cast_no_check (eq_refl (Some true)). Qed.
