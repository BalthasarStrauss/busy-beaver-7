(* BSIM7_11284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118818159417639 ops=46821721 p=8 *)
Lemma bsim_11284_00 : halts (TM_from_str "1RB1RC_0RC0LE_1LD0RE_1RB---_1RA1RF_1LG0LB_1RF1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
