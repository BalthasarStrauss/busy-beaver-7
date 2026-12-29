(* BSIM7_2367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44269036191 ops=14499744 p=10 *)
Lemma bsim_2367_00 : halts (TM_from_str "1RB---_0RC0LE_1RD0RG_1LB0RE_0LF0LD_0RA0LB_1RC1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 14499760). vm_cast_no_check (eq_refl (Some true)). Qed.
