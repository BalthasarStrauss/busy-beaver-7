(* BSIM7_18855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4867883087193 ops=25172760 p=12 *)
Lemma bsim_18855_00 : halts (TM_from_str "1RB0LA_0LC0RF_1RD1LB_1LD0LE_1LF0LA_1RB1LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
