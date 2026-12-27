(* BSIM7_5297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126168290981 ops=33488964 p=12 *)
Lemma bsim_5297_00 : halts (TM_from_str "1RB1RE_1LC1RA_1LA1LD_1LE0RA_1RC1LF_1LG0LC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33488980). vm_cast_no_check (eq_refl (Some true)). Qed.
