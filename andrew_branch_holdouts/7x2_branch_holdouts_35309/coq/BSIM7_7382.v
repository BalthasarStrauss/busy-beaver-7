(* BSIM7_7382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18663440253 ops=297007401 p=11 *)
Lemma bsim_7382_00 : halts (TM_from_str "1RB0LC_1RC---_0RD0LF_0RE1RA_1LF0RG_0LA1RD_1RF0RD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 297007417). vm_cast_no_check (eq_refl (Some true)). Qed.
