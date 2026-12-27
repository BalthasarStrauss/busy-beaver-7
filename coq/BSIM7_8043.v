(* BSIM7_8043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68928530459 ops=28583891 p=8 *)
Lemma bsim_8043_00 : halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LB_1RA0RE_1LD0RG_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28583907). vm_cast_no_check (eq_refl (Some true)). Qed.
