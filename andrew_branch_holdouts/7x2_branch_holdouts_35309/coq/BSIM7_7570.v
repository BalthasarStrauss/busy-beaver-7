(* BSIM7_7570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055911480483714 ops=385773990 p=12 *)
Lemma bsim_7570_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA1RG_0RA0RD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385774006). vm_cast_no_check (eq_refl (Some true)). Qed.
