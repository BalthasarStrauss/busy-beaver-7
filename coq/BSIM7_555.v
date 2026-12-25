(* BSIM7_555.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 555) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108420387459 ops=37603777 p=12 *)
Lemma bsim_555_00 : halts (TM_from_str "1RB1RF_1LC1RD_1LD1LB_1LA0RE_0RG1LF_0RA0LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37603793). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=157744181104 ops=37977651 p=12 *)
Lemma bsim_555_01 : halts (TM_from_str "1RB1RC_1LC1RF_1LD0LB_1LE1LC_1LA---_0RA1RG_0RC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37977667). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=119881320759 ops=38737649 p=12 *)
Lemma bsim_555_02 : halts (TM_from_str "1RB1LF_1LC1LB_1RD1RC_1RE0RE_1LA1RD_1LG0LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38737665). vm_cast_no_check (eq_refl (Some true)). Qed.
