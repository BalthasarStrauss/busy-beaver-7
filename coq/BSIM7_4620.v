(* BSIM7_4620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17180395441 ops=34545684 p=12 *)
Lemma bsim_4620_00 : halts (TM_from_str "1RB0RC_1RC0LG_1RD1RA_1LE1LF_---0RD_0LD1LG_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34545700). vm_cast_no_check (eq_refl (Some true)). Qed.
