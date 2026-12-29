(* BSIM7_492.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102658640835 ops=884994 p=12 *)
Lemma bsim_492_00 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 885010). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10075118554 ops=885938 p=10 *)
Lemma bsim_492_01 : halts (TM_from_str "1RB0LE_0RC---_1LD0LA_1RE1LG_1LC0RF_1LE0RC_0LB1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 885954). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10075118554 ops=885938 p=10 *)
Lemma bsim_492_02 : halts (TM_from_str "1RB0LE_0RC---_1LD0LA_1RE1LG_1LC0RF_1LE0RC_0RB1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 885954). vm_cast_no_check (eq_refl (Some true)). Qed.
