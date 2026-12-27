(* BSIM7_3195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44304008493152 ops=23447447 p=12 *)
Lemma bsim_3195_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1RB_1LA0LE_1LF1RG_0LD0RA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23447463). vm_cast_no_check (eq_refl (Some true)). Qed.
