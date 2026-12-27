(* BSIM7_2705.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2705) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61027475917392 ops=24863259 p=10 *)
Lemma bsim_2705_00 : halts (TM_from_str "1RB0LG_1RC0RA_0RD0RA_0RE---_0LF1RA_1RE1LG_0LA1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24863275). vm_cast_no_check (eq_refl (Some true)). Qed.
