(* BSIM7_14544.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66200964419018 ops=25219597 p=9 *)
Lemma bsim_14544_00 : halts (TM_from_str "1RB1LG_1LC0LA_0LD1LC_1LE0LB_1RF0RF_1LC0RE_1RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25219613). vm_cast_no_check (eq_refl (Some true)). Qed.
