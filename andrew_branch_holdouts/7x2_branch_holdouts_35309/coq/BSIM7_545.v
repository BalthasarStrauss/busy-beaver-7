(* BSIM7_545.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65155856604 ops=1100415 p=12 *)
Lemma bsim_545_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD1LG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100431). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65155856648 ops=1100417 p=12 *)
Lemma bsim_545_01 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD0LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100433). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65155856657 ops=1100417 p=12 *)
Lemma bsim_545_02 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD0LG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100433). vm_cast_no_check (eq_refl (Some true)). Qed.
