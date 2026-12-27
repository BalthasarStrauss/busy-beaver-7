(* BSIM7_8708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=185542996137261 ops=40436420 p=12 *)
Lemma bsim_8708_00 : halts (TM_from_str "1RB0RF_1RC1LD_1LB1RA_0RE0LB_---0LA_0RE1LG_1RG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40436436). vm_cast_no_check (eq_refl (Some true)). Qed.
