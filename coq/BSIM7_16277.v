(* BSIM7_16277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95911126081989 ops=20629491 p=12 *)
Lemma bsim_16277_00 : halts (TM_from_str "1RB1LE_0LC1LF_0RE1RD_1LA0RD_1RC1LG_---0LB_1LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20629507). vm_cast_no_check (eq_refl (Some true)). Qed.
