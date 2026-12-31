(* BSIM7_16611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28107186120863 ops=22416627 p=12 *)
Lemma bsim_16611_00 : halts (TM_from_str "1RB1LC_1RC1LA_1RD0LC_0LA1RE_1RF0RF_0RA0LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22416643). vm_cast_no_check (eq_refl (Some true)). Qed.
