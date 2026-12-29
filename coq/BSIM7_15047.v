(* BSIM7_15047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135557372727 ops=22908083 p=12 *)
Lemma bsim_15047_00 : halts (TM_from_str "1RB1LE_0LC0RC_0LE0RD_1RE---_1LF1RG_1RA0LB_0LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22908099). vm_cast_no_check (eq_refl (Some true)). Qed.
