(* BSIM7_11816.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11816) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15639473138135 ops=26403157 p=12 *)
Lemma bsim_11816_00 : halts (TM_from_str "1RB1RF_1LC1RE_---0LD_1LA1LD_0RA1RG_1RB1LC_0RB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26403173). vm_cast_no_check (eq_refl (Some true)). Qed.
