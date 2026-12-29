(* BSIM7_12874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96995353769 ops=32968905 p=12 *)
Lemma bsim_12874_00 : halts (TM_from_str "1RB0RE_1RC0RG_1RD1RA_1LA---_0LE1LF_0LA0LC_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32968921). vm_cast_no_check (eq_refl (Some true)). Qed.
