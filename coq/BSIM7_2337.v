(* BSIM7_2337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64152640332159 ops=32611905 p=12 *)
Lemma bsim_2337_00 : halts (TM_from_str "1RB0LE_0RC---_1LD0RF_1LE1LG_0LA1LD_1RC1LB_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32611921). vm_cast_no_check (eq_refl (Some true)). Qed.
