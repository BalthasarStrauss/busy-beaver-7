(* BSIM7_12533.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28730965014247 ops=33194281 p=12 *)
Lemma bsim_12533_00 : halts (TM_from_str "1RB1RE_1LC1RA_1LD1LC_1LE0LF_1RA0LF_0LG0RE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33194297). vm_cast_no_check (eq_refl (Some true)). Qed.
