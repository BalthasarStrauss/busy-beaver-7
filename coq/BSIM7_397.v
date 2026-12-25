(* BSIM7_397.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175132876217789 ops=42476326 p=8 *)
Lemma bsim_397_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_1LA0LD_1RD0RA_0RG0RB_0RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42476342). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=118608871746254 ops=53847790 p=12 *)
Lemma bsim_397_01 : halts (TM_from_str "1RB0LD_1RC1LG_1LA1RE_1LB1RC_1RF1LF_1LA0RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53847806). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=313304946313326 ops=57174276 p=12 *)
Lemma bsim_397_02 : halts (TM_from_str "1RB---_1RC0LF_0LD1RE_0LE1LD_1RF0LB_0RG0LG_0LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57174292). vm_cast_no_check (eq_refl (Some true)). Qed.
