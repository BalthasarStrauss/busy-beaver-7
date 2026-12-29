(* BSIM7_15237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70188377227254 ops=24506573 p=12 *)
Lemma bsim_15237_00 : halts (TM_from_str "1RB1LE_1RC0LC_1LD1LC_1RA1LB_0RE0RF_---1RG_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24506589). vm_cast_no_check (eq_refl (Some true)). Qed.
