(* BSIM7_4608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41097324938356 ops=31928352 p=12 *)
Lemma bsim_4608_00 : halts (TM_from_str "1RB0LG_1RC0RB_1LD0RB_0RE1LE_0LF1LA_1LD1RC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31928368). vm_cast_no_check (eq_refl (Some true)). Qed.
