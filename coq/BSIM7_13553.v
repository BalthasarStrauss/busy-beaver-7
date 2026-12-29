(* BSIM7_13553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37529938175602 ops=27961231 p=12 *)
Lemma bsim_13553_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LD1RB_1LE1LG_0LA1LC_0LA---_1LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27961247). vm_cast_no_check (eq_refl (Some true)). Qed.
