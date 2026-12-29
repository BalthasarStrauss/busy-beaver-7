(* BSIM7_13118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34320347716370 ops=21309269 p=12 *)
Lemma bsim_13118_00 : halts (TM_from_str "1RB0LG_0RC0RB_0LD1LA_0LE1LE_1RA1LF_1LC0LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21309285). vm_cast_no_check (eq_refl (Some true)). Qed.
