(* BSIM7_6891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90629721854648 ops=32616317 p=8 *)
Lemma bsim_6891_00 : halts (TM_from_str "1RB0RA_0LC0LF_0LE1RD_1LE0LG_1RA1LB_1LC0RE_---0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32616333). vm_cast_no_check (eq_refl (Some true)). Qed.
