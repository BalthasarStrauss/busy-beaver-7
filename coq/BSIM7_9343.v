(* BSIM7_9343.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9343) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=282255590467 ops=41930572 p=9 *)
Lemma bsim_9343_00 : halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1RE1LD_0RC1RA_0LA---_0LC0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41930588). vm_cast_no_check (eq_refl (Some true)). Qed.
