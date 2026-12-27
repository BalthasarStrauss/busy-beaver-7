(* BSIM7_10017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429281760393 ops=43740792 p=12 *)
Lemma bsim_10017_00 : halts (TM_from_str "1RB0LA_0RC0RB_1LD0LG_1LE---_1LG0LF_0RC1LE_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
