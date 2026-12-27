(* BSIM7_11050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112201446745 ops=25042346 p=12 *)
Lemma bsim_11050_00 : halts (TM_from_str "1RB1RF_1LC1RG_1LA0LD_0LE1LC_1RE0RA_0RC1RF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25042362). vm_cast_no_check (eq_refl (Some true)). Qed.
