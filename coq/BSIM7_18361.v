(* BSIM7_18361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77379629394 ops=22902925 p=12 *)
Lemma bsim_18361_00 : halts (TM_from_str "1RB0RB_0RC0RC_1LC1LD_0RE1LG_---0LF_1RA1LF_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22902941). vm_cast_no_check (eq_refl (Some true)). Qed.
