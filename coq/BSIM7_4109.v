(* BSIM7_4109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586313291772 ops=32465851 p=12 *)
Lemma bsim_4109_00 : halts (TM_from_str "1RB1LG_0RC0RB_0LD1LA_1LE---_1RF1RB_1RG1LF_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32465867). vm_cast_no_check (eq_refl (Some true)). Qed.
