(* BSIM7_1429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75288495106 ops=2405567 p=12 *)
Lemma bsim_1429_00 : halts (TM_from_str "1RB0RE_0RC0RF_1RD0RG_1LE0LD_1RA0LD_0RD---_0RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2405583). vm_cast_no_check (eq_refl (Some true)). Qed.
