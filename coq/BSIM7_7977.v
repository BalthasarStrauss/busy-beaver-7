(* BSIM7_7977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66279198508362 ops=20054422 p=7 *)
Lemma bsim_7977_00 : halts (TM_from_str "1RB1LF_0RC1RD_1LD1RC_1LE1RE_0LA0RA_1LG---_0LB0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20054438). vm_cast_no_check (eq_refl (Some true)). Qed.
