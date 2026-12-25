(* BSIM7_102.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178132973727 ops=49719023 p=12 *)
Lemma bsim_102_00 : halts (TM_from_str "1RB1RC_0LA0RA_0RD0LF_1LD1LE_1RA0LG_1LA1LC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49719039). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1794402924109092 ops=57213035 p=12 *)
Lemma bsim_102_01 : halts (TM_from_str "1RB1LG_1RC0LB_1RD0LG_1RE---_1RF0RA_1LA0LE_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57213051). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125100105225614 ops=57320810 p=12 *)
Lemma bsim_102_02 : halts (TM_from_str "1RB1RD_1LC1RE_1RD1LB_0RA1LE_0LF0LC_1LD1RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57320826). vm_cast_no_check (eq_refl (Some true)). Qed.
