(* BSIM7_039.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 39) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1116850457 ops=243795 p=12 *)
Lemma bsim_039_00 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1RG_1LF1LE_1RA0LE_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 243811). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1036751889 ops=264656 p=12 *)
Lemma bsim_039_01 : halts (TM_from_str "1RB0RB_1LA1RC_0RD0RA_1LE1RG_1LF1LE_1RA0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 264672). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4060715078 ops=273388 p=12 *)
Lemma bsim_039_02 : halts (TM_from_str "1RB1RD_0RC0RF_1RD0LF_1LE1RB_0LA0LE_1RB0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 273404). vm_cast_no_check (eq_refl (Some true)). Qed.
