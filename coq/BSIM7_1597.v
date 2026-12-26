(* BSIM7_1597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73232941399376 ops=24863259 p=10 *)
Lemma bsim_1597_00 : halts (TM_from_str "1RB0LG_1RC0RA_0RD0RA_0RE---_0LF1RA_1LG0RE_0LA1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24863275). vm_cast_no_check (eq_refl (Some true)). Qed.
