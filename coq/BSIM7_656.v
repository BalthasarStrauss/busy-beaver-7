(* BSIM7_656.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95162687202795 ops=28753958 p=12 *)
Lemma bsim_656_00 : halts (TM_from_str "1RB1LG_0LC1RE_1RE0LD_1LC1LD_---0RF_1RG0RC_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28753974). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=103075623572794 ops=28866015 p=9 *)
Lemma bsim_656_01 : halts (TM_from_str "1RB0RF_0LC0RF_0LG1LD_1LE---_1RF0LC_1LE0RA_1LF1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28866031). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70528657188431 ops=29471573 p=12 *)
Lemma bsim_656_02 : halts (TM_from_str "1RB---_0RC0RA_1RD0LA_1LE0RG_0LF0LE_1RB1RD_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
