(* BSIM7_13207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38299880374087 ops=31529279 p=12 *)
Lemma bsim_13207_00 : halts (TM_from_str "1RB0LD_1LC1RF_1LD0LC_1RE0LC_0LB1RD_0RA0RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31529295). vm_cast_no_check (eq_refl (Some true)). Qed.
