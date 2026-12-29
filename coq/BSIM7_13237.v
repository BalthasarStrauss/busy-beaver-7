(* BSIM7_13237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58731202337649 ops=36363801 p=12 *)
Lemma bsim_13237_00 : halts (TM_from_str "1RB0RB_1RC1RA_1LD1RB_1LG1LE_1LA1LF_0LD1RD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36363817). vm_cast_no_check (eq_refl (Some true)). Qed.
