(* BSIM7_9264.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84055097876278 ops=41549894 p=12 *)
Lemma bsim_9264_00 : halts (TM_from_str "1RB0LD_0RC0RB_0RD1RB_1LE1LA_1LF1LG_1RA0LE_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41549910). vm_cast_no_check (eq_refl (Some true)). Qed.
