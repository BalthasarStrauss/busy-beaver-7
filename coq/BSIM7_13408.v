(* BSIM7_13408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74405668757 ops=33037603 p=12 *)
Lemma bsim_13408_00 : halts (TM_from_str "1RB1LG_1RC1LD_1LD---_0LG0LE_1RF0LB_1RA0RD_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33037619). vm_cast_no_check (eq_refl (Some true)). Qed.
