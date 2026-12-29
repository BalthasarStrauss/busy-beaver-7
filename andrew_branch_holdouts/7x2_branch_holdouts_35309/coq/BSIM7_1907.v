(* BSIM7_1907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4788514840072 ops=7570091 p=12 *)
Lemma bsim_1907_00 : halts (TM_from_str "1RB---_1RC1RG_1LD0RF_0LA0LE_1LB0LE_0RD1RA_0RC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7570107). vm_cast_no_check (eq_refl (Some true)). Qed.
