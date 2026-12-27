(* BSIM7_7304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50996947894424 ops=31617707 p=12 *)
Lemma bsim_7304_00 : halts (TM_from_str "1RB---_0RC1RE_1RD0RF_1LE1RG_1LC0LE_0RD0LD_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31617723). vm_cast_no_check (eq_refl (Some true)). Qed.
