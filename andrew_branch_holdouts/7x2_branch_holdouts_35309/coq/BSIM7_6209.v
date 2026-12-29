(* BSIM7_6209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123182647588542 ops=102317021 p=12 *)
Lemma bsim_6209_00 : halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_0RA0LA_1RC0RF_0RG---_0RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 102317037). vm_cast_no_check (eq_refl (Some true)). Qed.
