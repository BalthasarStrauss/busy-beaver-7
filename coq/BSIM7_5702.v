(* BSIM7_5702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40126853868744 ops=36204381 p=12 *)
Lemma bsim_5702_00 : halts (TM_from_str "1RB1LA_0RC0RA_0RD0RE_1LE1RC_1LF0RG_0RD0LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36204397). vm_cast_no_check (eq_refl (Some true)). Qed.
