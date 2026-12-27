(* BSIM7_9737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256660628418 ops=42758782 p=12 *)
Lemma bsim_9737_00 : halts (TM_from_str "1RB1RE_0RC1LG_1LD0RA_1LE---_1RF0LB_0RG0RG_1LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42758798). vm_cast_no_check (eq_refl (Some true)). Qed.
