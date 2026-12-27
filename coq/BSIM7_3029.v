(* BSIM7_3029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89391521466540 ops=33599767 p=12 *)
Lemma bsim_3029_00 : halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RA0LF_---0RD_0RC1LG_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33599783). vm_cast_no_check (eq_refl (Some true)). Qed.
