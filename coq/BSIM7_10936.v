(* BSIM7_10936.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10936) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225943772675532 ops=46194327 p=12 *)
Lemma bsim_10936_00 : halts (TM_from_str "1RB0RG_1RC1RB_0RD0LG_1LE---_1LF1LG_0LG1LE_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46194343). vm_cast_no_check (eq_refl (Some true)). Qed.
