(* BSIM7_9060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20409053029469 ops=20776915 p=8 *)
Lemma bsim_9060_00 : halts (TM_from_str "1RB1RA_0RC---_1RD0LF_1RE0RA_1LF0RG_0LG1LF_1RC0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20776931). vm_cast_no_check (eq_refl (Some true)). Qed.
