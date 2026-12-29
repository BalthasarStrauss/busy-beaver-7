(* BSIM7_2947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36110675860 ops=26151919 p=12 *)
Lemma bsim_2947_00 : halts (TM_from_str "1RB---_1LC1RF_0RA0LD_1LE0RG_1LA1LD_0RG1RF_0LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
