(* BSIM7_9135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50806262317 ops=28928230 p=12 *)
Lemma bsim_9135_00 : halts (TM_from_str "1RB1RD_1RC1RA_1LD0RB_0LG1LE_---0LF_1RB1LA_1RD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28928246). vm_cast_no_check (eq_refl (Some true)). Qed.
