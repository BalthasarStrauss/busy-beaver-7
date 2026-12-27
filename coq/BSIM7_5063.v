(* BSIM7_5063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41707793159480 ops=33153990 p=12 *)
Lemma bsim_5063_00 : halts (TM_from_str "1RB---_0LC0RE_1LD1LB_1LA0LG_0RF1RE_1LB1RF_1RE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33154006). vm_cast_no_check (eq_refl (Some true)). Qed.
