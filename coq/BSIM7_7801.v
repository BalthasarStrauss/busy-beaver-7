(* BSIM7_7801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87223903063 ops=30870317 p=9 *)
Lemma bsim_7801_00 : halts (TM_from_str "1RB0RE_1LC0RD_1LD0LB_0RA0LB_0RG1RF_1RD---_0RD0LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 30870333). vm_cast_no_check (eq_refl (Some true)). Qed.
