(* BSIM7_448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6405683978374 ops=6618674 p=12 *)
Lemma bsim_448_00 : halts (TM_from_str "1RB0LA_1LC1RD_0RG1LA_1RF0RE_1LB0RC_1RA0RF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6618690). vm_cast_no_check (eq_refl (Some true)). Qed.
