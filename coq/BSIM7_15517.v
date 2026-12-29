(* BSIM7_15517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39700615869 ops=26678186 p=12 *)
Lemma bsim_15517_00 : halts (TM_from_str "1RB1LF_0RC1LF_0LD0RA_1LE1LG_1LF1LD_0LA1RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26678202). vm_cast_no_check (eq_refl (Some true)). Qed.
