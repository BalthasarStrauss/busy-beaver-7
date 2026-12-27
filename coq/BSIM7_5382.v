(* BSIM7_5382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56884151356 ops=23511261 p=12 *)
Lemma bsim_5382_00 : halts (TM_from_str "1RB1RC_1LC0RA_1RD1LC_---1RE_0RG0LF_1RA1LE_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23511277). vm_cast_no_check (eq_refl (Some true)). Qed.
