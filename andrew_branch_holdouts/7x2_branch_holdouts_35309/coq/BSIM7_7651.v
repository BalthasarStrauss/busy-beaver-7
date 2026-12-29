(* BSIM7_7651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40109431430 ops=455359300 p=12 *)
Lemma bsim_7651_00 : halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_1RE0LB_0RC0RG_1RB0RA_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 455359316). vm_cast_no_check (eq_refl (Some true)). Qed.
