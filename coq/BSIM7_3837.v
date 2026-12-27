(* BSIM7_3837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14306486466421 ops=27320905 p=12 *)
Lemma bsim_3837_00 : halts (TM_from_str "1RB---_1LC1RD_0RB1LA_1LE0RC_0LF0LD_1LG1RF_1LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27320921). vm_cast_no_check (eq_refl (Some true)). Qed.
