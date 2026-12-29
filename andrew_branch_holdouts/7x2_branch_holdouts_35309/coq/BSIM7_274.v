(* BSIM7_274.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17022931702 ops=535573 p=8 *)
Lemma bsim_274_00 : halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_------") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28764890028 ops=538013 p=10 *)
Lemma bsim_274_01 : halts (TM_from_str "1RB0RF_1LC0LG_0RF0LD_1RE0LC_1RE1RA_1LG0RE_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 538029). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28764890028 ops=538013 p=10 *)
Lemma bsim_274_02 : halts (TM_from_str "1RB0RF_1LC0RG_0RF0LD_1RE0LC_1RE1RA_1LG0RE_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 538029). vm_cast_no_check (eq_refl (Some true)). Qed.
