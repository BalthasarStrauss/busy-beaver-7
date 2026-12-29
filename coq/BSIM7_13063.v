(* BSIM7_13063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35115550735571 ops=33194281 p=12 *)
Lemma bsim_13063_00 : halts (TM_from_str "1RB1RD_1LC1RA_1LD1LC_1LE0LF_1RA0LB_1LG0RE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33194297). vm_cast_no_check (eq_refl (Some true)). Qed.
