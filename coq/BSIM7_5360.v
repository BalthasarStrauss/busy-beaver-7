(* BSIM7_5360.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16704672401875 ops=21406174 p=7 *)
Lemma bsim_5360_00 : halts (TM_from_str "1RB0LG_1LC0RC_1RE1LD_1RB0LD_1RF1RG_1RA1LC_---0RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21406190). vm_cast_no_check (eq_refl (Some true)). Qed.
