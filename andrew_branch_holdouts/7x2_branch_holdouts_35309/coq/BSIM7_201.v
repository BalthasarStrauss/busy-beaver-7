(* BSIM7_201.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10819938237 ops=487070 p=8 *)
Lemma bsim_201_00 : halts (TM_from_str "1RB0RA_0RC---_0LD1RD_0LE1RA_1LF1LE_1RC0LG_1LG0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10819938234 ops=487070 p=8 *)
Lemma bsim_201_01 : halts (TM_from_str "1RB0RA_0RC---_0LD1RD_0LE1RA_1LF1LE_1RC0LG_1RA0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10819938236 ops=487070 p=8 *)
Lemma bsim_201_02 : halts (TM_from_str "1RB0RA_0RC---_0LD1RD_0LE1RA_1LF1LE_1RC0LG_1RC0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.
