(* BSIM7_4140.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4140) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41800686231397 ops=35607854 p=12 *)
Lemma bsim_4140_00 : halts (TM_from_str "1RB0RE_0RC1RA_1RD0RD_1LE0RC_1RG0LF_1LE1LF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35607870). vm_cast_no_check (eq_refl (Some true)). Qed.
