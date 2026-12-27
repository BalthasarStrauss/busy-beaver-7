(* BSIM7_2815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55422620153132 ops=35252285 p=10 *)
Lemma bsim_2815_00 : halts (TM_from_str "1RB---_0LC0LA_1LE0RD_1LB0RG_1LF0LE_1RG1LB_1RD0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35252301). vm_cast_no_check (eq_refl (Some true)). Qed.
