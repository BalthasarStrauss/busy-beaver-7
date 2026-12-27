(* BSIM7_11483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429454534289 ops=47496736 p=12 *)
Lemma bsim_11483_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_0LC0LE_---1LF_1LG0LF_0RB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47496752). vm_cast_no_check (eq_refl (Some true)). Qed.
