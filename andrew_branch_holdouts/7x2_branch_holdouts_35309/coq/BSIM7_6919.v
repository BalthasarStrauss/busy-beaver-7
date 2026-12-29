(* BSIM7_6919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150402067760 ops=230369230 p=4 *)
Lemma bsim_6919_00 : halts (TM_from_str "1RB0RF_0LC---_1RE0RD_1LB0LA_0LF0LD_1RG1LE_0RA0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 230369246). vm_cast_no_check (eq_refl (Some true)). Qed.
