(* BSIM7_18085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116759977914179 ops=20130998 p=12 *)
Lemma bsim_18085_00 : halts (TM_from_str "1RB0LD_1RC0RG_1LD0LE_1RA0LA_0LD0RF_0RE0RA_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20131014). vm_cast_no_check (eq_refl (Some true)). Qed.
