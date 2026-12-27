(* BSIM7_10639.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16680242435386 ops=32584095 p=12 *)
Lemma bsim_10639_00 : halts (TM_from_str "1RB---_0RC1RE_1LD0RA_0LE0LD_1RF1LD_1RG0RB_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32584111). vm_cast_no_check (eq_refl (Some true)). Qed.
