(* BSIM7_8916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=273457913222 ops=41052919 p=9 *)
Lemma bsim_8916_00 : halts (TM_from_str "1RB1LG_0RC1RB_1LD1RA_0LE0LF_1LA0LD_1RF1RC_---0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41052935). vm_cast_no_check (eq_refl (Some true)). Qed.
