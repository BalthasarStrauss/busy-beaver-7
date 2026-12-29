(* BSIM7_12495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64638886375 ops=28650317 p=12 *)
Lemma bsim_12495_00 : halts (TM_from_str "1RB1LF_0RC0LG_1RD0RF_1RE1RC_1LA---_0LB1LG_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28650333). vm_cast_no_check (eq_refl (Some true)). Qed.
