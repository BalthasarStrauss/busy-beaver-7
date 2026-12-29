(* BSIM7_294.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 294) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51541051890 ops=559287 p=12 *)
Lemma bsim_294_00 : halts (TM_from_str "1RB0LD_1RC1RE_0RD1RA_1LE0RB_0LA1RF_1RG0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 559303). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31181679589 ops=560395 p=12 *)
Lemma bsim_294_01 : halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_0LE0RG_1LF0RA_0LC1LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 560411). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51541312476 ops=561681 p=12 *)
Lemma bsim_294_02 : halts (TM_from_str "1RB---_1LC1LB_0LD1LA_1RE0LB_0RF0RG_0RA0RD_0LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 561697). vm_cast_no_check (eq_refl (Some true)). Qed.
