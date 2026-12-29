(* BSIM7_546.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65155856646 ops=1100417 p=12 *)
Lemma bsim_546_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD1LG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100433). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65155856657 ops=1100417 p=12 *)
Lemma bsim_546_01 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100433). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65155856608 ops=1100417 p=12 *)
Lemma bsim_546_02 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1100433). vm_cast_no_check (eq_refl (Some true)). Qed.
