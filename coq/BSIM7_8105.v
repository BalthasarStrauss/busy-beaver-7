(* BSIM7_8105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106308031741 ops=35719180 p=10 *)
Lemma bsim_8105_00 : halts (TM_from_str "1RB1RC_1LA---_1LE0RD_0RC1RG_0LE0LF_1LG0LA_1RD1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35719196). vm_cast_no_check (eq_refl (Some true)). Qed.
