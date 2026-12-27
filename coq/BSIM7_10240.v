(* BSIM7_10240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104241987522647 ops=43882425 p=12 *)
Lemma bsim_10240_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_1RC1LG_0LG1LF_1LD---_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43882441). vm_cast_no_check (eq_refl (Some true)). Qed.
