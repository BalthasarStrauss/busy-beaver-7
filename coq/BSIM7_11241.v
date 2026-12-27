(* BSIM7_11241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88596972580029 ops=46678226 p=12 *)
Lemma bsim_11241_00 : halts (TM_from_str "1RB---_1RC1RF_1LD0LD_0LE1LC_1RA1RB_0RG0RG_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46678242). vm_cast_no_check (eq_refl (Some true)). Qed.
