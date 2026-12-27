(* BSIM7_8908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71862254470889 ops=41008560 p=10 *)
Lemma bsim_8908_00 : halts (TM_from_str "1RB---_1RC1LG_1RD0RF_0RE1RE_1LF1RA_0RB1RC_0LB0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41008576). vm_cast_no_check (eq_refl (Some true)). Qed.
