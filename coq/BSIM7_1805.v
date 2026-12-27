(* BSIM7_1805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61680633036900 ops=26323142 p=10 *)
Lemma bsim_1805_00 : halts (TM_from_str "1RB1RF_1RC0LC_1LD1LE_1RF0LE_1LB1LC_---1RG_1RF0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26323158). vm_cast_no_check (eq_refl (Some true)). Qed.
