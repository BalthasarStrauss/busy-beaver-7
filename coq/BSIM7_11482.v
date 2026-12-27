(* BSIM7_11482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429439510489 ops=47496736 p=12 *)
Lemma bsim_11482_00 : halts (TM_from_str "1RB0LD_1RC1RG_1LA0RA_---1LE_1LF0LE_0RB1RA_1RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47496752). vm_cast_no_check (eq_refl (Some true)). Qed.
