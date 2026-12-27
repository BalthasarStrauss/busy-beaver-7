(* BSIM7_10015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=237001057160839 ops=43740792 p=12 *)
Lemma bsim_10015_00 : halts (TM_from_str "1RB---_1LC1RF_0LD1LB_1RE1LA_0RF0RE_1LC0LG_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
