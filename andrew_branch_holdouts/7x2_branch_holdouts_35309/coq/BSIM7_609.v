(* BSIM7_609.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153907000067 ops=1486251 p=12 *)
Lemma bsim_609_00 : halts (TM_from_str "1RB1RE_1RC1LD_1LD0RA_---0LE_1RF0LE_0RG1RD_0LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153908121141 ops=1486251 p=12 *)
Lemma bsim_609_01 : halts (TM_from_str "1RB1RE_1RC1LD_1LD0RA_---0LE_1RF0LE_1RG1RD_0LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153907000067 ops=1486251 p=12 *)
Lemma bsim_609_02 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_---0LE_1RF0LE_0RG1RD_0LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486267). vm_cast_no_check (eq_refl (Some true)). Qed.
