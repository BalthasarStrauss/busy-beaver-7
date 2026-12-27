(* BSIM7_2527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11422167493032 ops=20946202 p=8 *)
Lemma bsim_2527_00 : halts (TM_from_str "1RB0RC_0LC---_1LE1LD_1RE1LG_0LA1RF_0RE1LA_1LA0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20946218). vm_cast_no_check (eq_refl (Some true)). Qed.
