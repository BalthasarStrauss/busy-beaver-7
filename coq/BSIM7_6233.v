(* BSIM7_6233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153697117578257 ops=37884731 p=12 *)
Lemma bsim_6233_00 : halts (TM_from_str "1RB0LF_1LC0LB_1RD0LB_1RG0LE_1RD1RF_0RE---_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37884747). vm_cast_no_check (eq_refl (Some true)). Qed.
