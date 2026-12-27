(* BSIM7_2886.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23576832262593 ops=36042695 p=8 *)
Lemma bsim_2886_00 : halts (TM_from_str "1RB1LB_1RC0LB_1LD1RD_0RE0LA_0LA1RF_0RB1RG_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36042711). vm_cast_no_check (eq_refl (Some true)). Qed.
