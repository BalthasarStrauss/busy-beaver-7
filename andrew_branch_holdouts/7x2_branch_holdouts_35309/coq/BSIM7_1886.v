(* BSIM7_1886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3574302119002 ops=7164491 p=12 *)
Lemma bsim_1886_00 : halts (TM_from_str "1RB1LG_1LC0RG_0LD0LC_1RE1RA_1RF---_0LB1RD_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7164507). vm_cast_no_check (eq_refl (Some true)). Qed.
