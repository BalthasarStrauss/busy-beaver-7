(* BSIM7_1304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36804964216218 ops=21757552 p=7 *)
Lemma bsim_1304_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LD1LA_1LB0LD_0LC1RF_1RC0RG_0RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21757568). vm_cast_no_check (eq_refl (Some true)). Qed.
