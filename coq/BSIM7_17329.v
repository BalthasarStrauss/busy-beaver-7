(* BSIM7_17329.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33192379039655 ops=21415870 p=10 *)
Lemma bsim_17329_00 : halts (TM_from_str "1RB0LE_0RC1RF_0LD1RG_0RE1LA_1LA0LG_1RC---_0RA0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
