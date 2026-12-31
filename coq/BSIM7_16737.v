(* BSIM7_16737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9103132429227 ops=21905647 p=12 *)
Lemma bsim_16737_00 : halts (TM_from_str "1RB1LG_1RC0RF_0LD1RE_0LG1LC_---1RF_1LA0RA_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21905663). vm_cast_no_check (eq_refl (Some true)). Qed.
