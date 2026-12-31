(* BSIM7_15914.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40124041112167 ops=27689186 p=12 *)
Lemma bsim_15914_00 : halts (TM_from_str "1RB0LD_0LC0LA_1LA1RC_1RE0RB_1RF1RC_1LC1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27689202). vm_cast_no_check (eq_refl (Some true)). Qed.
