(* BSIM7_298.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53164293340 ops=569166 p=12 *)
Lemma bsim_298_00 : halts (TM_from_str "1RB0LD_1RC1RE_0RD1RA_1LE0RB_0LA0RF_1RG0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 569182). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72180474489 ops=570346 p=12 *)
Lemma bsim_298_01 : halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_0RG1RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 570362). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17023116469 ops=573822 p=8 *)
Lemma bsim_298_02 : halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE0RD_1RB0LF_1LD1LE_1RC0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573838). vm_cast_no_check (eq_refl (Some true)). Qed.
