(* BSIM7_16951.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23475753255536 ops=23417355 p=12 *)
Lemma bsim_16951_00 : halts (TM_from_str "1RB0LG_1RC1RE_0RD0RE_1LB0RA_1LF1RB_0LA0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23417371). vm_cast_no_check (eq_refl (Some true)). Qed.
