(* BSIM7_181.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10818359565 ops=483539 p=8 *)
Lemma bsim_181_00 : halts (TM_from_str "1RB1RA_1LC1RG_---1LD_0RA1LE_1LF0LE_0RC0LC_0RB0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 483555). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359564 ops=483539 p=8 *)
Lemma bsim_181_01 : halts (TM_from_str "1RB1RA_1LC1RG_---1LD_0RA1LE_1LF0LE_0RC0LC_0RC0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 483555). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359564 ops=483539 p=8 *)
Lemma bsim_181_02 : halts (TM_from_str "1RB1RA_1LC1RG_---1LD_0RA1LE_1LF0LE_0RC0LC_1RC0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 483555). vm_cast_no_check (eq_refl (Some true)). Qed.
