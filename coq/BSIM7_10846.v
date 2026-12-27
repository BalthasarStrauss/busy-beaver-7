(* BSIM7_10846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29878649867 ops=45583336 p=4 *)
Lemma bsim_10846_00 : halts (TM_from_str "1RB0RE_1RC---_1LD0RG_0RD0LE_1LF1RC_1RC0LF_1RA0RC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 45583352). vm_cast_no_check (eq_refl (Some true)). Qed.
