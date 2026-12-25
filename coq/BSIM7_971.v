(* BSIM7_971.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37124576893431 ops=28022324 p=8 *)
Lemma bsim_971_00 : halts (TM_from_str "1RB---_0RC1LF_0LD1RG_0RE1RG_1LF1RC_1LB0LF_1RA1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28022340). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62788629778633 ops=28362161 p=12 *)
Lemma bsim_971_01 : halts (TM_from_str "1RB0LD_0RC0RB_1RD1RB_0LE1LF_1LA1LD_1LE1LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28362177). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39496064379 ops=28503290 p=10 *)
Lemma bsim_971_02 : halts (TM_from_str "1RB0RA_1LC0LC_0LD0RD_1RA1LE_0LF1LG_0LB0RG_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28503306). vm_cast_no_check (eq_refl (Some true)). Qed.
