(* BSIM7_17381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68630439547337 ops=20326083 p=12 *)
Lemma bsim_17381_00 : halts (TM_from_str "1RB0RA_1LC0RF_0LF1LD_1LE---_0LC1RF_1RG0LB_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20326099). vm_cast_no_check (eq_refl (Some true)). Qed.
