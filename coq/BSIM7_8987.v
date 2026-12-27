(* BSIM7_8987.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8987) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31781964046 ops=41319588 p=12 *)
Lemma bsim_8987_00 : halts (TM_from_str "1RB---_0LC0RC_1LG0RD_1LE0LF_0LF1LF_1RA1LG_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41319604). vm_cast_no_check (eq_refl (Some true)). Qed.
