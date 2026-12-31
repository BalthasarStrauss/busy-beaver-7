(* BSIM7_17265.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64152668077949 ops=24161204 p=12 *)
Lemma bsim_17265_00 : halts (TM_from_str "1RB1RG_0RC1RA_1LD0RB_0LE---_1RA0LF_1LE1RD_1LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24161220). vm_cast_no_check (eq_refl (Some true)). Qed.
