(* BSIM7_2093.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2093) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40272938887730 ops=29859660 p=12 *)
Lemma bsim_2093_00 : halts (TM_from_str "1RB0LE_0RC1RD_1LA0RD_1RC0LG_1RA0LF_1RB1LE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29859676). vm_cast_no_check (eq_refl (Some true)). Qed.
