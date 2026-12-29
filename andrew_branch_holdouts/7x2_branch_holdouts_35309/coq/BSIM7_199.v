(* BSIM7_199.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10819938234 ops=487070 p=8 *)
Lemma bsim_199_00 : halts (TM_from_str "1RB0RA_0RC---_0LD1RD_0LE1RA_1LF1LE_1RC0LG_0RA0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10819938254 ops=487070 p=8 *)
Lemma bsim_199_01 : halts (TM_from_str "1RB0RA_0RC---_0LD1RD_0LE1RA_1LF1LE_1RC0LG_0RD0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10819938234 ops=487070 p=8 *)
Lemma bsim_199_02 : halts (TM_from_str "1RB0RA_0RC---_0LD1RD_0LE1RA_1LF1LE_1RC0LG_1LA0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.
