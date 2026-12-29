(* BSIM7_11613.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11613) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3771377765507 ops=39545006 p=12 *)
Lemma bsim_11613_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0LB_0RA0RD_1LF0LE_0LG---_0LB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39545022). vm_cast_no_check (eq_refl (Some true)). Qed.
