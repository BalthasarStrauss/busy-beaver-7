(* BSIM7_18803.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18803) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78926675224979 ops=24903943 p=12 *)
Lemma bsim_18803_00 : halts (TM_from_str "1RB1RE_1RC0RB_0RD1RA_1RE0RE_1LF0LG_0LA0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24903959). vm_cast_no_check (eq_refl (Some true)). Qed.
