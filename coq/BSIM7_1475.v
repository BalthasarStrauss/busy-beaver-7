(* BSIM7_1475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141137515551641 ops=23983675 p=12 *)
Lemma bsim_1475_00 : halts (TM_from_str "1RB0LD_1RC1LE_1LA1RF_0RC0LC_1LG1LB_1RE0RC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23983691). vm_cast_no_check (eq_refl (Some true)). Qed.
