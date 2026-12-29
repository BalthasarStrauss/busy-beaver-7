(* BSIM7_678.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123123582130 ops=1507562 p=12 *)
Lemma bsim_678_00 : halts (TM_from_str "1RB1RF_0LC1RC_---1RD_0RE0RA_1RF0LA_1LG1RD_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184683050962 ops=1507562 p=12 *)
Lemma bsim_678_01 : halts (TM_from_str "1RB1RF_0LC1RC_---1RD_1LE0RA_1LD1RE_1LG1RD_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903316546 ops=1507562 p=12 *)
Lemma bsim_678_02 : halts (TM_from_str "1RB1RF_0LC1RC_---1RD_1RE0RA_1LD0LC_1LG1RD_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
