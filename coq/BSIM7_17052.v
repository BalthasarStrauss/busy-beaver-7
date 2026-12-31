(* BSIM7_17052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17052) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16471207508326 ops=20247371 p=12 *)
Lemma bsim_17052_00 : halts (TM_from_str "1RB---_0RC0RD_1LA1LE_1LE0RC_1RF0LE_0LC0RG_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20247387). vm_cast_no_check (eq_refl (Some true)). Qed.
