(* BSIM7_6113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42470221702 ops=89235667 p=4 *)
Lemma bsim_6113_00 : halts (TM_from_str "1RB1LG_0RC0RB_0RD0RA_1LE0RC_0LF---_1RG0RD_0LA0LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 89235683). vm_cast_no_check (eq_refl (Some true)). Qed.
