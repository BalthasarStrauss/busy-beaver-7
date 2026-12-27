(* BSIM7_2383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=143465196319571 ops=33044055 p=12 *)
Lemma bsim_2383_00 : halts (TM_from_str "1RB1LB_1LC0LA_0LG1RD_1RE0LC_0RF0RE_1LF1LA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33044071). vm_cast_no_check (eq_refl (Some true)). Qed.
