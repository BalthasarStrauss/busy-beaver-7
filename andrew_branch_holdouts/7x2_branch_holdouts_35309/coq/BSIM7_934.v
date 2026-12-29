(* BSIM7_934.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114747168439 ops=1627062 p=12 *)
Lemma bsim_934_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RB0LE_0LD1LE_1RG1RA_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627078). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=114747168435 ops=1627062 p=12 *)
Lemma bsim_934_01 : halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LA1LD_1RF1LC_1RF0RA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627078). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=114747168429 ops=1627062 p=12 *)
Lemma bsim_934_02 : halts (TM_from_str "1RB0LD_1RC1RG_1LA0RE_0LA1LD_1RF1LC_1RF0RA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1627078). vm_cast_no_check (eq_refl (Some true)). Qed.
