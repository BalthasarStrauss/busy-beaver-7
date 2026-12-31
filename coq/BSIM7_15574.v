(* BSIM7_15574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78067106255 ops=24267821 p=12 *)
Lemma bsim_15574_00 : halts (TM_from_str "1RB1LB_0LC1RF_1LE1RD_1RC0LA_1RB1LE_0RG1LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24267837). vm_cast_no_check (eq_refl (Some true)). Qed.
