(* BSIM7_8792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14050304003346 ops=40531293 p=12 *)
Lemma bsim_8792_00 : halts (TM_from_str "1RB---_1RC0RG_1LD0RB_1LB1LE_1RD0LF_1LC0LA_0RE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40531309). vm_cast_no_check (eq_refl (Some true)). Qed.
