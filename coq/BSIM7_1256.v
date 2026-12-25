(* BSIM7_1256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26055813648979 ops=22595349 p=12 *)
Lemma bsim_1256_00 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_0RF0RE_1RG1LD_0LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22595365). vm_cast_no_check (eq_refl (Some true)). Qed.
