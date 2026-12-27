(* BSIM7_9369.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9369) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=351843964160124 ops=42076153 p=12 *)
Lemma bsim_9369_00 : halts (TM_from_str "1RB0LB_1LC1RG_1RF0RD_1RE0LD_1RC---_1LG1LC_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42076169). vm_cast_no_check (eq_refl (Some true)). Qed.
