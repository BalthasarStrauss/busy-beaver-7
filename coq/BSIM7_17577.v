(* BSIM7_17577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61027469167098 ops=24807276 p=10 *)
Lemma bsim_17577_00 : halts (TM_from_str "1RB0LG_1RC0RA_1RD0RA_0RE---_0LF1RA_1LG1LG_0LA1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24807292). vm_cast_no_check (eq_refl (Some true)). Qed.
