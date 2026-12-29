(* BSIM7_6611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12118087860 ops=135518896 p=12 *)
Lemma bsim_6611_00 : halts (TM_from_str "1RB1LG_0RC0LG_1RD---_0RE1RA_1RF1LA_1LE0RD_1RC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 135518912). vm_cast_no_check (eq_refl (Some true)). Qed.
