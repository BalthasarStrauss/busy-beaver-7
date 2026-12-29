(* BSIM7_2293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7883945755155 ops=13199698 p=12 *)
Lemma bsim_2293_00 : halts (TM_from_str "1RB1LA_1LC1RF_0LD0LC_0RE1RB_1RF0RC_0RA1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 13199714). vm_cast_no_check (eq_refl (Some true)). Qed.
