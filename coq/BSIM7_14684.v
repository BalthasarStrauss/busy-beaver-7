(* BSIM7_14684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26055813648963 ops=22595349 p=12 *)
Lemma bsim_14684_00 : halts (TM_from_str "1RB---_1LC1RB_1RE1LD_0LB1LG_0RF0RE_1RG1LC_0LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22595365). vm_cast_no_check (eq_refl (Some true)). Qed.
