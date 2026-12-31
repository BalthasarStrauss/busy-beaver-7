(* BSIM7_16451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44630162272940 ops=20139668 p=12 *)
Lemma bsim_16451_00 : halts (TM_from_str "1RB0RE_0RC1RG_1RD0LG_1LE1RA_0LF0LE_0RG1RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20139684). vm_cast_no_check (eq_refl (Some true)). Qed.
