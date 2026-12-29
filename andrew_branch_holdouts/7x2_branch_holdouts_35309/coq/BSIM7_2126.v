(* BSIM7_2126.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2126) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93924427968 ops=8762756 p=5 *)
Lemma bsim_2126_00 : halts (TM_from_str "1RB0LA_1RC1RF_0RD1RG_1LE1LA_1LA---_1RA0RB_0RE0RF") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 8762772). vm_cast_no_check (eq_refl (Some true)). Qed.
