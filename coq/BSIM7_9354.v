(* BSIM7_9354.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=230112429056846 ops=42001667 p=12 *)
Lemma bsim_9354_00 : halts (TM_from_str "1RB1LB_1RC0LB_1LD0RD_0LA1RE_1RF0RC_---1RG_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42001683). vm_cast_no_check (eq_refl (Some true)). Qed.
