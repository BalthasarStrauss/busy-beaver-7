(* BSIM7_3633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75109669555603 ops=39894140 p=10 *)
Lemma bsim_3633_00 : halts (TM_from_str "1RB---_1RC0RC_1RD0RF_0RE0LC_1LF1RA_0LG0LF_1RC1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39894156). vm_cast_no_check (eq_refl (Some true)). Qed.
