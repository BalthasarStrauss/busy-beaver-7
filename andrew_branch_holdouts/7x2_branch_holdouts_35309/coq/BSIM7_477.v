(* BSIM7_477.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 477) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21014169628 ops=856769 p=12 *)
Lemma bsim_477_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_0RG0RE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 856785). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21014169628 ops=856769 p=12 *)
Lemma bsim_477_01 : halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_1LG0RE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 856785). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21014169628 ops=856769 p=12 *)
Lemma bsim_477_02 : halts (TM_from_str "1RB1LD_1RC0RF_1LA0RA_1RC1LE_1LD0LE_1RG0RE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 856785). vm_cast_no_check (eq_refl (Some true)). Qed.
