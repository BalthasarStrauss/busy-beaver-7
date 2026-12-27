(* BSIM7_3383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118518098305551 ops=38734113 p=10 *)
Lemma bsim_3383_00 : halts (TM_from_str "1RB0RF_1RC---_1RD0RE_1LD1RC_1LF1RA_1LG0RC_1RD0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38734129). vm_cast_no_check (eq_refl (Some true)). Qed.
