(* BSIM7_14161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47907266348358 ops=24098145 p=8 *)
Lemma bsim_14161_00 : halts (TM_from_str "1RB0RA_1LC1RF_1RA1LD_0LE1LG_0LB1LE_0LF1LA_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24098161). vm_cast_no_check (eq_refl (Some true)). Qed.
