(* BSIM7_15443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72253791649 ops=26520911 p=12 *)
Lemma bsim_15443_00 : halts (TM_from_str "1RB0LC_1RC0RG_1LD0RE_1RC1LA_0RF0LC_1LF0LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26520927). vm_cast_no_check (eq_refl (Some true)). Qed.
