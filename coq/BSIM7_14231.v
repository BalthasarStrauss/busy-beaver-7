(* BSIM7_14231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11371531564561 ops=21165051 p=12 *)
Lemma bsim_14231_00 : halts (TM_from_str "1RB1LA_1RC0LG_0RD0LF_1RE0RB_1LF0RC_0LA0RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21165067). vm_cast_no_check (eq_refl (Some true)). Qed.
