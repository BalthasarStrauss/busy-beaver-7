(* BSIM7_5087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5128931698710 ops=21387814 p=12 *)
Lemma bsim_5087_00 : halts (TM_from_str "1RB1RG_0RC0RA_0LD0RE_1LC1RF_1LG0LF_1LE---_0RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21387830). vm_cast_no_check (eq_refl (Some true)). Qed.
