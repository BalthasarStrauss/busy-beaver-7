(* BSIM7_716.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 716) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123122461056 ops=1507563 p=12 *)
Lemma bsim_716_00 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122461075 ops=1507563 p=12 *)
Lemma bsim_716_01 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122461060 ops=1507563 p=12 *)
Lemma bsim_716_02 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
