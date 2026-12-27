(* BSIM7_8290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149677615388 ops=38968326 p=8 *)
Lemma bsim_8290_00 : halts (TM_from_str "1RB---_1RC0RB_0LD1LG_0RF1LE_0LC1LC_1RE0RG_1LD1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38968342). vm_cast_no_check (eq_refl (Some true)). Qed.
