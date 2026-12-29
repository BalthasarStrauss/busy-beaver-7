(* BSIM7_7521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20139777963799057 ops=378946198 p=12 *)
Lemma bsim_7521_00 : halts (TM_from_str "1RB0LB_1LA1LC_0LG1LD_1LE0RG_1RF0RA_0LE0RF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 378946214). vm_cast_no_check (eq_refl (Some true)). Qed.
