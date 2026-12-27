(* BSIM7_9361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5337854383688 ops=42038477 p=12 *)
Lemma bsim_9361_00 : halts (TM_from_str "1RB0RC_1LC0RG_0RE1LD_0LE---_1LF1RB_1LA0LB_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42038493). vm_cast_no_check (eq_refl (Some true)). Qed.
