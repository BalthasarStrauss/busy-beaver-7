(* BSIM7_3623.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49744463760058 ops=39780247 p=12 *)
Lemma bsim_3623_00 : halts (TM_from_str "1RB0LG_1RC0RD_1LB1RF_0LA0RE_0RF1RB_0RG---_1LD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39780263). vm_cast_no_check (eq_refl (Some true)). Qed.
