(* BSIM7_10680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=165241215303267 ops=40688501 p=10 *)
Lemma bsim_10680_00 : halts (TM_from_str "1RB---_1LC0RC_1RD1LA_1RE0LC_1LF0RA_1LG0LF_0RC0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40688517). vm_cast_no_check (eq_refl (Some true)). Qed.
