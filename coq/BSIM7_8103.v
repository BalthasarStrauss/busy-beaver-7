(* BSIM7_8103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30462924843 ops=35683842 p=12 *)
Lemma bsim_8103_00 : halts (TM_from_str "1RB---_1LC1RD_1LA0RC_0RE1RB_1RF0LG_1LG1RF_0LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35683858). vm_cast_no_check (eq_refl (Some true)). Qed.
