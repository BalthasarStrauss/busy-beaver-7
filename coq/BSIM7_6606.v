(* BSIM7_6606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177958561493816 ops=35679482 p=12 *)
Lemma bsim_6606_00 : halts (TM_from_str "1RB1LE_1RC1RA_1RD0RB_1LE1RB_0LF0LA_---0LG_0LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35679498). vm_cast_no_check (eq_refl (Some true)). Qed.
