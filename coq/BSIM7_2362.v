(* BSIM7_2362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34466902196 ops=32836313 p=12 *)
Lemma bsim_2362_00 : halts (TM_from_str "1RB0RD_1RC0RG_0LA0RF_1LE0RA_0LA0LE_1RD1RE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32836329). vm_cast_no_check (eq_refl (Some true)). Qed.
