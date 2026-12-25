(* BSIM7_589.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=328960376176 ops=54281601 p=12 *)
Lemma bsim_589_00 : halts (TM_from_str "1RB1LD_1RC1RB_1LA0RF_0LG0LE_1LC1RG_---0LA_0RE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54281617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=274148615102 ops=54281601 p=12 *)
Lemma bsim_589_01 : halts (TM_from_str "1RB1LE_1LC1RB_1LA1RD_---1RC_0LG0LF_1LC1RG_0RF0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54281617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211182336675 ops=55122396 p=12 *)
Lemma bsim_589_02 : halts (TM_from_str "1RB1RA_0LC0RF_1LG1LD_1LE0LC_1LA0RC_0LC1RB_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55122412). vm_cast_no_check (eq_refl (Some true)). Qed.
