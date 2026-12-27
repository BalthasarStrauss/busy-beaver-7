(* BSIM7_8522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62705120361 ops=20823772 p=12 *)
Lemma bsim_8522_00 : halts (TM_from_str "1RB0LG_1LC0LA_1RE0LD_0LB1LD_0RA0RF_1RC0RF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20823788). vm_cast_no_check (eq_refl (Some true)). Qed.
