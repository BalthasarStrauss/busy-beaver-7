(* BSIM7_18780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23860829298403 ops=24878820 p=12 *)
Lemma bsim_18780_00 : halts (TM_from_str "1RB---_1RC1RA_1RD0RB_0RE0LG_1LF1RC_1LD1RC_0LD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24878836). vm_cast_no_check (eq_refl (Some true)). Qed.
