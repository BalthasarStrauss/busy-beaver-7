(* BSIM7_2296.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22865109154120 ops=13623045 p=12 *)
Lemma bsim_2296_00 : halts (TM_from_str "1RB---_1RC0LC_1LD1RG_1LF1LE_1LA0RB_1LG1RC_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 13623061). vm_cast_no_check (eq_refl (Some true)). Qed.
