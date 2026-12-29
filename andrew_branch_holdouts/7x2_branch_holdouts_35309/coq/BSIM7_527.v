(* BSIM7_527.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12160892495 ops=1054914 p=6 *)
Lemma bsim_527_00 : halts (TM_from_str "1RB0LD_0RC---_1LC1RD_0RE1LE_1LF0LA_1LD0LG_1RA1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1054930). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15200371024 ops=1054914 p=6 *)
Lemma bsim_527_01 : halts (TM_from_str "1RB0LD_0RC---_1LC1RD_0RE1LE_1LF0LA_1LD1LG_0RB1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1054930). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15200371024 ops=1054914 p=6 *)
Lemma bsim_527_02 : halts (TM_from_str "1RB0LD_0RC---_1LC1RD_0RE1LE_1LF0LA_1LD1LG_1RB1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1054930). vm_cast_no_check (eq_refl (Some true)). Qed.
