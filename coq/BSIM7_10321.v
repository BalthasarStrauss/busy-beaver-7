(* BSIM7_10321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36011385955242 ops=44018722 p=7 *)
Lemma bsim_10321_00 : halts (TM_from_str "1RB0LD_1RC1RG_1LA1RF_0LE0LD_1RF0LA_0RG---_0RB0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44018738). vm_cast_no_check (eq_refl (Some true)). Qed.
