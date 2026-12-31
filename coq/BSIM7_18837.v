(* BSIM7_18837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62769966052 ops=25115054 p=12 *)
Lemma bsim_18837_00 : halts (TM_from_str "1RB0RA_1LC1RE_0LC0LD_1LE0RF_1RA1RG_0LB---_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25115070). vm_cast_no_check (eq_refl (Some true)). Qed.
