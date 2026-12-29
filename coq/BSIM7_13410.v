(* BSIM7_13410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73008217179528 ops=33463152 p=12 *)
Lemma bsim_13410_00 : halts (TM_from_str "1RB1RD_0LC1RF_0RD1LB_1RE0RE_0RA0LA_0RG1LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33463168). vm_cast_no_check (eq_refl (Some true)). Qed.
