(* BSIM7_10283.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156466757056880 ops=43896962 p=12 *)
Lemma bsim_10283_00 : halts (TM_from_str "1RB0LD_1LC0RF_0LD0LC_1RE1RB_0RA0RB_1LE1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43896978). vm_cast_no_check (eq_refl (Some true)). Qed.
