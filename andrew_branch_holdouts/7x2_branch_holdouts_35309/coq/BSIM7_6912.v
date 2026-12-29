(* BSIM7_6912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12149409601 ops=229623617 p=12 *)
Lemma bsim_6912_00 : halts (TM_from_str "1RB0RD_0RC0LB_0LD1RE_1LB0LG_0RA1RF_1RD---_1RE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 229623633). vm_cast_no_check (eq_refl (Some true)). Qed.
