(* BSIM7_10008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10008) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429259224609 ops=43740786 p=12 *)
Lemma bsim_10008_00 : halts (TM_from_str "1RB1RE_1LC0RG_---0LD_1LE1LF_1RA0LB_1LG0LF_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
