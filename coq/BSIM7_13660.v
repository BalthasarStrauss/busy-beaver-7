(* BSIM7_13660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50979056140 ops=22317357 p=12 *)
Lemma bsim_13660_00 : halts (TM_from_str "1RB0RD_1RC1RB_0LD1RA_0LE1LD_1LF1LA_1RG1RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22317373). vm_cast_no_check (eq_refl (Some true)). Qed.
