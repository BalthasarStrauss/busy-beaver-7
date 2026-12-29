(* BSIM7_11769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43340001192 ops=21056886 p=12 *)
Lemma bsim_11769_00 : halts (TM_from_str "1RB1LA_0RC0RD_1LD0LA_1LE0LF_0RA1LC_0RB0LG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21056902). vm_cast_no_check (eq_refl (Some true)). Qed.
