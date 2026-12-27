(* BSIM7_5262.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67320280531 ops=29367428 p=12 *)
Lemma bsim_5262_00 : halts (TM_from_str "1RB1LA_1RC1LB_0LA1RD_0RB0LE_1RF1LD_1RG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29367444). vm_cast_no_check (eq_refl (Some true)). Qed.
