(* BSIM7_17270.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17270) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52960086376661 ops=24191657 p=12 *)
Lemma bsim_17270_00 : halts (TM_from_str "1RB0RD_1RC---_1RD0LF_1LE1RF_1RF0LD_0RC0RG_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24191673). vm_cast_no_check (eq_refl (Some true)). Qed.
