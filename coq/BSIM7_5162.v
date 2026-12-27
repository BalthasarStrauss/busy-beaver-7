(* BSIM7_5162.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5162) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=313718446652 ops=29912498 p=10 *)
Lemma bsim_5162_00 : halts (TM_from_str "1RB0RC_0RC---_0LD1RC_1RE0RE_1RF0LG_1LE1RA_0LE0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29912514). vm_cast_no_check (eq_refl (Some true)). Qed.
