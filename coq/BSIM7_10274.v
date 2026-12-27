(* BSIM7_10274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=622097745579006 ops=43891646 p=12 *)
Lemma bsim_10274_00 : halts (TM_from_str "1RB1LE_1RC0LF_1LD0RC_1LA1RC_---0RB_1LG1LF_1RD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43891662). vm_cast_no_check (eq_refl (Some true)). Qed.
