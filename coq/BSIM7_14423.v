(* BSIM7_14423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47677820755348 ops=21342466 p=10 *)
Lemma bsim_14423_00 : halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA0RB_0RD0RF_0RG---_0LC0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21342482). vm_cast_no_check (eq_refl (Some true)). Qed.
