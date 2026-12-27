(* BSIM7_8202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128091121718 ops=38382015 p=12 *)
Lemma bsim_8202_00 : halts (TM_from_str "1RB1RG_0LC1RC_0RE1LD_1LC0LA_---1RF_1RB1RA_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38382031). vm_cast_no_check (eq_refl (Some true)). Qed.
