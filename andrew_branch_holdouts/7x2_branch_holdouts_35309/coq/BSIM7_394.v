(* BSIM7_394.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 394) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61088756986 ops=721610 p=10 *)
Lemma bsim_394_00 : halts (TM_from_str "1RB0RD_1RC---_1RD0RG_1LE0RF_0LA0LD_1RD0RA_0RE1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 721626). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088756986 ops=721610 p=10 *)
Lemma bsim_394_01 : halts (TM_from_str "1RB0RD_1RC---_1RD0RG_1LE0RF_0LA0LD_1RD1LA_0RE1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 721626). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088756986 ops=721610 p=10 *)
Lemma bsim_394_02 : halts (TM_from_str "1RB0RD_1RC---_1RD0RG_1LE0RF_0LA0LD_1RD1RA_0RE1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 721626). vm_cast_no_check (eq_refl (Some true)). Qed.
