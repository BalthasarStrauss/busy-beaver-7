(* BSIM7_1818.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1818) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1628931359782 ops=5999528 p=12 *)
Lemma bsim_1818_00 : halts (TM_from_str "1RB1LA_0LC1RE_1LD1RC_0RB0LD_0RA1RF_0RE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5999544). vm_cast_no_check (eq_refl (Some true)). Qed.
