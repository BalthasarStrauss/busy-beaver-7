(* BSIM7_12862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38311390295057 ops=31566277 p=12 *)
Lemma bsim_12862_00 : halts (TM_from_str "1RB0RG_0RC1RB_1LD1RA_0LE0LD_1RF1LD_1RA0RD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31566293). vm_cast_no_check (eq_refl (Some true)). Qed.
