(* BSIM7_5775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72305452471 ops=26184134 p=12 *)
Lemma bsim_5775_00 : halts (TM_from_str "1RB0LG_0RC1RA_1LD0RA_1LE0RE_---0LF_1LA1LC_1RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26184150). vm_cast_no_check (eq_refl (Some true)). Qed.
