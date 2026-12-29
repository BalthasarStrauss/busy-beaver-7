(* BSIM7_7529.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16111823493541541 ops=378946206 p=12 *)
Lemma bsim_7529_00 : halts (TM_from_str "1RB1RC_1LA0RA_0RG1RD_1RE0LG_1LF0LB_1LA0LF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 378946222). vm_cast_no_check (eq_refl (Some true)). Qed.
