(* BSIM7_2610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56696813822207 ops=29750636 p=10 *)
Lemma bsim_2610_00 : halts (TM_from_str "1RB0LA_0RC0RD_1LA0RA_0LC1RE_1RF---_1RG1RC_1LC0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29750652). vm_cast_no_check (eq_refl (Some true)). Qed.
