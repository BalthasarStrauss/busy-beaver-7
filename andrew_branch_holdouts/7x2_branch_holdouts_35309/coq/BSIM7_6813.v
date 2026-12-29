(* BSIM7_6813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169608233627 ops=220017572 p=4 *)
Lemma bsim_6813_00 : halts (TM_from_str "1RB1LF_0RC0RB_1RD0RA_1LE---_1RC1LE_0LA0LG_1LD1LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 220017588). vm_cast_no_check (eq_refl (Some true)). Qed.
