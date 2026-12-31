(* BSIM7_15792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219601108893 ops=23721658 p=8 *)
Lemma bsim_15792_00 : halts (TM_from_str "1RB0RC_1RC0RG_1RD0RF_1LE0RF_0LF0LD_1RA0LD_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23721674). vm_cast_no_check (eq_refl (Some true)). Qed.
