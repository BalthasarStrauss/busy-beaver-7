(* BSIM7_293.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51541051892 ops=559287 p=12 *)
Lemma bsim_293_00 : halts (TM_from_str "1RB0LD_1RC1RE_0RD1RA_1LE0RB_0LA0RF_1RF0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 559303). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51541051892 ops=559287 p=12 *)
Lemma bsim_293_01 : halts (TM_from_str "1RB0LD_1RC1RE_0RD1RA_1LE0RB_0LA1RF_0RF0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 559303). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51541051890 ops=559287 p=12 *)
Lemma bsim_293_02 : halts (TM_from_str "1RB0LD_1RC1RE_0RD1RA_1LE0RB_0LA1RF_0RG0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 559303). vm_cast_no_check (eq_refl (Some true)). Qed.
