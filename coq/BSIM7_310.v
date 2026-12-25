(* BSIM7_310.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26995288188 ops=87348473 p=12 *)
Lemma bsim_310_00 : halts (TM_from_str "1RB0RB_0LC0RE_1RA1LD_1LB1LF_1RA0RA_0LG0RA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 87348489). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=337411288078 ops=90352338 p=12 *)
Lemma bsim_310_01 : halts (TM_from_str "1RB0LG_1LC0RA_0RD1LB_0LA1RE_0RF1RF_---1RC_1LA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 90352354). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=79067935329060 ops=95470615 p=12 *)
Lemma bsim_310_02 : halts (TM_from_str "1RB1RF_0LC---_0RA1LD_1RC1LE_0LD1RC_0RG0LD_0RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 95470631). vm_cast_no_check (eq_refl (Some true)). Qed.
