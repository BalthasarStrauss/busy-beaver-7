(* BSIM7_710.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123125023525 ops=1507563 p=12 *)
Lemma bsim_710_00 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_0RE0LD_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125023521 ops=1507563 p=12 *)
Lemma bsim_710_01 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_0RE0RB_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125023523 ops=1507563 p=12 *)
Lemma bsim_710_02 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_0RE1LA_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
