(* BSIM7_3672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57998398789260 ops=23204166 p=12 *)
Lemma bsim_3672_00 : halts (TM_from_str "1RB1LE_1LC1RD_1RD0LB_0RE0RC_1LF0LC_1LG1RD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23204182). vm_cast_no_check (eq_refl (Some true)). Qed.
