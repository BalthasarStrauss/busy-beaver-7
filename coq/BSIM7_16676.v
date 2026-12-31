(* BSIM7_16676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17471527315447 ops=20767214 p=12 *)
Lemma bsim_16676_00 : halts (TM_from_str "1RB1LF_1LC0RF_1LA0LD_0LE---_1LB0RG_0RE0RC_0LC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20767230). vm_cast_no_check (eq_refl (Some true)). Qed.
