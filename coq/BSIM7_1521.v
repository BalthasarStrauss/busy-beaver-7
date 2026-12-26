(* BSIM7_1521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=291648008897 ops=20076390 p=11 *)
Lemma bsim_1521_00 : halts (TM_from_str "1RB0RB_1RC0LD_1LB0RF_1LA1RE_1LC0RG_0RE0LC_1RA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 20076406). vm_cast_no_check (eq_refl (Some true)). Qed.
