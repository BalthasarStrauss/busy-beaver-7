(* BSIM7_1897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2859461299585 ops=7267376 p=12 *)
Lemma bsim_1897_00 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1RE0LB_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7267392). vm_cast_no_check (eq_refl (Some true)). Qed.
