(* BSIM7_10111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40124042829507 ops=27860921 p=12 *)
Lemma bsim_10111_00 : halts (TM_from_str "1RB0LD_0LC0LA_1LA1RC_1RE0RB_1RF1RD_1LC1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27860937). vm_cast_no_check (eq_refl (Some true)). Qed.
