(* BSIM7_10303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208701228240 ops=43986576 p=12 *)
Lemma bsim_10303_00 : halts (TM_from_str "1RB0LF_1RC0RC_0RD1RA_1LE0LG_0LA---_0LD1LA_0RE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43986592). vm_cast_no_check (eq_refl (Some true)). Qed.
