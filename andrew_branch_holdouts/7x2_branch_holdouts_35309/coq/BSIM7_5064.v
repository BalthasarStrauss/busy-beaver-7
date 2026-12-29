(* BSIM7_5064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=466698174896562 ops=71059116 p=12 *)
Lemma bsim_5064_00 : halts (TM_from_str "1RB---_1LC0RC_1RD0LC_0RE1RA_0LB1RF_0RG0LG_0LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71059132). vm_cast_no_check (eq_refl (Some true)). Qed.
