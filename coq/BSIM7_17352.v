(* BSIM7_17352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26854208784 ops=23693661 p=8 *)
Lemma bsim_17352_00 : halts (TM_from_str "1RB0LF_0RC0RB_0LD1LA_1LC0LE_0LA---_1RD0LG_0RA1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23693677). vm_cast_no_check (eq_refl (Some true)). Qed.
