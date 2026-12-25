(* BSIM7_671.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 671) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63422580511 ops=20617593 p=12 *)
Lemma bsim_671_00 : halts (TM_from_str "1RB1LA_1LC0RF_1RD1LD_1RE1LG_1RB1RF_1RB0RC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20617609). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20124250533266 ops=20623475 p=10 *)
Lemma bsim_671_01 : halts (TM_from_str "1RB---_1RC1LG_1RD1RD_0RE0RF_1LF1RA_0RB0RE_0LB0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20623491). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31112472497963 ops=20736999 p=12 *)
Lemma bsim_671_02 : halts (TM_from_str "1RB---_1LC1LD_0RC1LA_1RG0LE_1RF0LF_1LE1LB_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20737015). vm_cast_no_check (eq_refl (Some true)). Qed.
