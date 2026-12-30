(* BSIM7_860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140840475152 ops=2143515590 p=12 *)
Lemma bsim_860_00 : halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA1RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2143515606). vm_cast_no_check (eq_refl (Some true)). Qed.
