(* BSIM7_15335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51582098933591 ops=24833836 p=12 *)
Lemma bsim_15335_00 : halts (TM_from_str "1RB---_1RC0RB_0LC0RD_0RE1RF_0LF1LA_1LG1RA_1RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24833852). vm_cast_no_check (eq_refl (Some true)). Qed.
