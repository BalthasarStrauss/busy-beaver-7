(* BSIM7_867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140840475170 ops=2143515590 p=12 *)
Lemma bsim_867_00 : halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA1RE_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2143515606). vm_cast_no_check (eq_refl (Some true)). Qed.
