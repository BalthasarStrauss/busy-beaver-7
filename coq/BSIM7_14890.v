(* BSIM7_14890.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14890) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68123630319 ops=25649786 p=12 *)
Lemma bsim_14890_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RG0RE_1RF0RC_0RA1RC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25649802). vm_cast_no_check (eq_refl (Some true)). Qed.
