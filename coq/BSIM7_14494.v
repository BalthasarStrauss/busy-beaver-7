(* BSIM7_14494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63422585713 ops=20617593 p=12 *)
Lemma bsim_14494_00 : halts (TM_from_str "1RB0RC_1LC0RA_1RD1LD_1RE1LF_0LE1RA_---0LG_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20617609). vm_cast_no_check (eq_refl (Some true)). Qed.
