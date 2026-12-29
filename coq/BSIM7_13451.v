(* BSIM7_13451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127490168626007 ops=41037332 p=12 *)
Lemma bsim_13451_00 : halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_1RA0LA_0LD1RG_0LD---_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41037348). vm_cast_no_check (eq_refl (Some true)). Qed.
