(* BSIM7_17015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20731870505408 ops=23515236 p=12 *)
Lemma bsim_17015_00 : halts (TM_from_str "1RB1RF_1RC1RB_1RD0RA_1LE1LD_0RB0LD_1RG1RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23515252). vm_cast_no_check (eq_refl (Some true)). Qed.
