(* BSIM7_14412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4891563675289 ops=20930528 p=8 *)
Lemma bsim_14412_00 : halts (TM_from_str "1RB0LA_1RC1RE_0RD1RA_0LE0RF_1LA0LG_1RC0RA_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20930544). vm_cast_no_check (eq_refl (Some true)). Qed.
