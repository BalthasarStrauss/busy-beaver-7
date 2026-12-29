(* BSIM7_13262.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97123747637152 ops=39980412 p=4 *)
Lemma bsim_13262_00 : halts (TM_from_str "1RB0LE_1RC1LD_1LD0RD_1RE0LD_0LB1RF_0RG---_1RA1LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 39980428). vm_cast_no_check (eq_refl (Some true)). Qed.
