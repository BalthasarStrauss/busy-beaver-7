(* BSIM7_2274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46804969881589 ops=31834217 p=7 *)
Lemma bsim_2274_00 : halts (TM_from_str "1RB1RA_0RC1LE_1LD1RF_1LB---_0LB0LE_0RG1RA_0RD0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31834233). vm_cast_no_check (eq_refl (Some true)). Qed.
