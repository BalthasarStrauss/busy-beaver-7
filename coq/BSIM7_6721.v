(* BSIM7_6721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74474431017 ops=28326246 p=12 *)
Lemma bsim_6721_00 : halts (TM_from_str "1RB1LG_0RC1LF_1RD0RA_1LE0LF_0RF1LD_---1RA_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28326262). vm_cast_no_check (eq_refl (Some true)). Qed.
