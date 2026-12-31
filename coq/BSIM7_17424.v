(* BSIM7_17424.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39768124075323 ops=24393416 p=12 *)
Lemma bsim_17424_00 : halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_0RC1RF_1LF1RD_0LA1LA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24393432). vm_cast_no_check (eq_refl (Some true)). Qed.
