(* BSIM7_4488.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64011196445810 ops=33212354 p=12 *)
Lemma bsim_4488_00 : halts (TM_from_str "1RB0RB_0RC1RC_1LD1RA_1LE0LF_1RF0LE_0LG0LD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33212370). vm_cast_no_check (eq_refl (Some true)). Qed.
