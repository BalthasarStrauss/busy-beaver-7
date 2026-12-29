(* BSIM7_484.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21014487202 ops=856769 p=12 *)
Lemma bsim_484_00 : halts (TM_from_str "1RB1LE_1RC0RG_1LD0RA_---0RE_1RC1LF_1LE0LF_1LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 856785). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21014487202 ops=856769 p=12 *)
Lemma bsim_484_01 : halts (TM_from_str "1RB1LE_1RC0RG_1LD0RA_---0RE_1RC1LF_1LE0LF_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 856785). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=21014169628 ops=856769 p=12 *)
Lemma bsim_484_02 : halts (TM_from_str "1RB1LE_1RC0RG_1LD0RA_---1LE_1RC1LF_1LE0LF_0LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 856785). vm_cast_no_check (eq_refl (Some true)). Qed.
