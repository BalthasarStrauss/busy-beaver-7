(* BSIM7_13539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35197333845329 ops=26401367 p=12 *)
Lemma bsim_13539_00 : halts (TM_from_str "1RB1LF_1RC0RE_0RD1RA_1LE0RG_0LA---_0LA0LF_0RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26401383). vm_cast_no_check (eq_refl (Some true)). Qed.
