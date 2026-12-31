(* BSIM7_17246.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75420276071 ops=23142889 p=12 *)
Lemma bsim_17246_00 : halts (TM_from_str "1RB0RB_1LC0RC_1LD1LA_0LE---_1RG1LF_0LB1LE_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23142905). vm_cast_no_check (eq_refl (Some true)). Qed.
