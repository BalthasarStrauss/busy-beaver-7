(* BSIM7_18668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68135547863 ops=21255996 p=12 *)
Lemma bsim_18668_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LA0LB_0RB0RC_1RD0LF_0LG0RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21256012). vm_cast_no_check (eq_refl (Some true)). Qed.
