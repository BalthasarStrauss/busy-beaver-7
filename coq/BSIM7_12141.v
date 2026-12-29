(* BSIM7_12141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90791825725 ops=28040705 p=12 *)
Lemma bsim_12141_00 : halts (TM_from_str "1RB1LD_1LC1LF_1RE1RA_0LG0LB_1LA1RC_1LA0RC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28040721). vm_cast_no_check (eq_refl (Some true)). Qed.
