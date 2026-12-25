(* BSIM7_151.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=436038339690052 ops=34769703 p=12 *)
Lemma bsim_151_00 : halts (TM_from_str "1RB0RG_1RC0LD_1LB1RG_---0LE_1LF0LA_1LB1LE_1RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34769719). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=209213408615177 ops=42318722 p=12 *)
Lemma bsim_151_01 : halts (TM_from_str "1RB1LF_0LC0LE_0RA1LD_1LB1RG_0RA0LF_1RA0LD_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42318738). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=568765592480610 ops=80946938 p=12 *)
Lemma bsim_151_02 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_1LE0LD_0LF1LC_1LA1LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 80946954). vm_cast_no_check (eq_refl (Some true)). Qed.
