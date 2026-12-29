(* BSIM7_403.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116920034018 ops=725899 p=12 *)
Lemma bsim_403_00 : halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_0RG1RE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725915). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=116920034014 ops=725899 p=12 *)
Lemma bsim_403_01 : halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_1RG1RE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725915). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=116920033976 ops=725899 p=12 *)
Lemma bsim_403_02 : halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_1RG1RE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725915). vm_cast_no_check (eq_refl (Some true)). Qed.
