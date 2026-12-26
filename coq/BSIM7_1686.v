(* BSIM7_1686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735406963841 ops=25172760 p=12 *)
Lemma bsim_1686_00 : halts (TM_from_str "1RB1LE_1LC0RA_0LG0RD_1LB0LE_0RF---_0LD0RA_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
