(* BSIM7_12232.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12232) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105153477539474 ops=39450473 p=10 *)
Lemma bsim_12232_00 : halts (TM_from_str "1RB0LC_1LC1RF_1RE0LD_1LC0LD_0RA1RE_0RG---_1LG1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39450489). vm_cast_no_check (eq_refl (Some true)). Qed.
