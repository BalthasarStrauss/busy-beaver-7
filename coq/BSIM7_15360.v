(* BSIM7_15360.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54201821542 ops=26433871 p=12 *)
Lemma bsim_15360_00 : halts (TM_from_str "1RB1LE_0RC1RB_0LD1RF_1LD0LE_1LA0RG_0RA0LB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26433887). vm_cast_no_check (eq_refl (Some true)). Qed.
