(* BSIM7_2372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187639117183174 ops=32951893 p=10 *)
Lemma bsim_2372_00 : halts (TM_from_str "1RB0LD_1LC1RC_1RD1LA_1LB0RE_1RC0RF_1RG0RC_---0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32951909). vm_cast_no_check (eq_refl (Some true)). Qed.
