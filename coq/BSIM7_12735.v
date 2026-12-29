(* BSIM7_12735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97772099070 ops=34843363 p=12 *)
Lemma bsim_12735_00 : halts (TM_from_str "1RB1RF_0RC1LD_0LD1RE_1LB1LC_0RA0RD_1RC1RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34843379). vm_cast_no_check (eq_refl (Some true)). Qed.
