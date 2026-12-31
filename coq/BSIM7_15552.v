(* BSIM7_15552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2695657910504 ops=21812186 p=12 *)
Lemma bsim_15552_00 : halts (TM_from_str "1RB0RC_1RC---_1LD1RC_1LF1RE_0RA0RD_1LG0LA_0RG0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21812202). vm_cast_no_check (eq_refl (Some true)). Qed.
