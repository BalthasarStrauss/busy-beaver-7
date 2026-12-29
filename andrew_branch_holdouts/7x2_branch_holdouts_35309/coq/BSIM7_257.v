(* BSIM7_257.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43120898967 ops=520016 p=10 *)
Lemma bsim_257_00 : halts (TM_from_str "1RB1LE_1RC0RF_0RD1RG_1LD1RA_1RC0LE_---0RD_0LG1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 520032). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43120898965 ops=520016 p=10 *)
Lemma bsim_257_01 : halts (TM_from_str "1RB1LE_1RC0RF_0RD1RG_1LD1RA_1RC0LE_---0RD_1LD1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 520032). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43120898963 ops=520016 p=10 *)
Lemma bsim_257_02 : halts (TM_from_str "1RB1LE_1RC0RF_0RD1RG_1LD1RA_1RC0LE_---0RD_1LE1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 520032). vm_cast_no_check (eq_refl (Some true)). Qed.
