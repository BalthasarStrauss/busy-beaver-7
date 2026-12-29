(* BSIM7_1564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=305878090557 ops=3045594 p=12 *)
Lemma bsim_1564_00 : halts (TM_from_str "1RB---_1RC1RA_1LD0RB_0RE1RD_1LF1RC_0LG0LF_1LB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3045610). vm_cast_no_check (eq_refl (Some true)). Qed.
